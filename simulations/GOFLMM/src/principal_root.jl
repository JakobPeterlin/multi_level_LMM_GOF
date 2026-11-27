"""Principal symmetric square root and inverse root in random-effect space.

Independent connected components of the grouping graph are diagonalised
separately. Thus single-level and nested designs do not require a dense
matrix spanning all their groups. Historical SqrtFactor remains available.
"""
struct PrincipalRootFactor{T}
    indices::Vector{Vector{Int}}
    positive::Vector{Matrix{T}}
    inverse::Vector{Matrix{T}}
    kmax::Int
end

# Some LAPACK backends fail in syevr on heavily repeated boundary spectra.
# Retry the same symmetric problem with QR iteration; successful default
# decompositions retain their exact previous arithmetic and eigenbasis.
function principal_gram_eigen(gram)
    try
        return eigen(Symmetric(gram))
    catch err
        (err isa LinearAlgebra.LAPACKException && err.info > 0) || rethrow()
        values, vectors = LinearAlgebra.LAPACK.syev!('V', 'U', copy(gram))
        return Eigen(values, vectors)
    end
end

function PrincipalRootFactor(ran_efs::Vector{RandomTerm{T}}) where {T}
    isempty(ran_efs) && return PrincipalRootFactor{T}(
        Vector{Int}[],Matrix{T}[],Matrix{T}[],0)
    counts=[Int(re.groups.n) for re in ran_efs]
    widths=[Int(re.groups.k) for re in ran_efs]
    gs=cumsum([0; counts]); cs=cumsum([0; counts.*widths])
    parent=collect(1:gs[end])
    function root!(g)
        while parent[g]!=g
            parent[g]=parent[parent[g]]
            g=parent[g]
        end
        return g
    end
    n=size(first(ran_efs).Z,2)
    for obs in 1:n
        a=root!(Int(ran_efs[1].groups.refs[obs]))
        for l in 2:length(ran_efs)
            b=root!(gs[l]+Int(ran_efs[l].groups.refs[obs]))
            a!=b && (parent[b]=a)
        end
    end
    components=Dict{Int,Vector{Int}}()
    for l in eachindex(ran_efs), g in 1:counts[l]
        inds=get!(components,root!(gs[l]+g),Int[])
        append!(inds,(cs[l]+(g-1)*widths[l]+1):(cs[l]+g*widths[l]))
    end
    indices=sort!(collect(values(components));by=first)
    owner=zeros(Int,cs[end]); position=similar(owner)
    for (b,inds) in enumerate(indices), (j,c) in enumerate(inds)
        owner[c]=b; position[c]=j
    end
    grams=[zeros(T,length(inds),length(inds)) for inds in indices]
    localcols=Vector{Int}(undef,sum(widths))
    vals=Vector{T}(undef,sum(widths))
    for obs in 1:n
        at=0; block=0
        for l in eachindex(ran_efs)
            g=Int(ran_efs[l].groups.refs[obs])
            for j in 1:widths[l]
                at+=1
                col=cs[l]+(g-1)*widths[l]+j
                block=owner[col]
                localcols[at]=position[col]
                vals[at]=ran_efs[l].Zλ[j,obs]
            end
        end
        gram=grams[block]
        for a in eachindex(vals), b in eachindex(vals)
            gram[localcols[a],localcols[b]]+=vals[a]*vals[b]
        end
    end
    positive=Matrix{T}[]; inverse=Matrix{T}[]
    for gram in grams
        E=principal_gram_eigen(gram)
        s=sqrt.(one(T).+max.(E.values,zero(T)))
        # At a zero eigenvalue these coefficients are +1/2 and -1/2;
        # the surrounding Zλ factors remove the corresponding null direction.
        push!(positive,(E.vectors.*transpose(inv.(one(T).+s)))*E.vectors')
        push!(inverse,(E.vectors.*transpose(-inv.(s.*(one(T).+s))))*E.vectors')
    end
    return PrincipalRootFactor{T}(indices,positive,inverse,maximum(length,indices;init=0))
end

function principal_apply!(out,src,F::PrincipalRootFactor{T},matrices) where {T}
    # Gather noncontiguous component columns to retain BLAS multiplication.
    input=Matrix{T}(undef,size(src,1),F.kmax)
    output=similar(input)
    for (inds,mat) in zip(F.indices,matrices)
        k=length(inds)
        a=view(input,:,1:k); b=view(output,:,1:k)
        copyto!(a,view(src,:,inds))
        mul!(b,a,mat)
        copyto!(view(out,:,inds),b)
    end
    return out
end

apply_A!(out,src,F::PrincipalRootFactor) = principal_apply!(out,src,F,F.positive)
apply_B!(out,src,F::PrincipalRootFactor) = principal_apply!(out,src,F,F.inverse)
