## Data examples for the "Application" section: public data sets with several levels of random
## effects, each with a sequence of models from a simple (misspecified) one to a richer one.
## See report.md for the sources, licences and the evidence of misspecification.

"""
    load_dataset(name) -> DataFrame

The prepared data of an application:
* `:egsingle` – mlmRev::egsingle (US Sustaining Effects Study): maths scores (IRT scale) on
  yearly occasions of 1,721 children nested in 60 schools, n = 7,230, with the child and
  school covariates (RDatasets).
* `:kb07` – Kronmüller & Barr (2007): response times of 56 subjects crossed with 32 items,
  n = 1,789; `lrt = log(rt_trunc)` (MixedModelsDatasets via `MixedModels.dataset`). The only
  covariates are the three binary experimental factors `spkr`, `prec` and `load`.
* `:fggk21` – Fühner, Golle, Granacher & Kliegl (2021): the 20 m sprint (`Run`) of the fitness
  tests of third graders in schools crossed with cohorts, n ≈ 105k; children subsampled to
  `n_max` (MixedModelsDatasets).
* `:radon` – US EPA radon survey (Gelman & Hill 2007): log radon of houses nested in counties
  nested in 8 states/areas, n ≈ 12,400 (downloaded to `data/exp_raw/radon`).
"""
function load_dataset(name::Symbol; n_max=typemax(Int), seed=1)
    if name == :egsingle
        e = RDatasets.dataset("mlmRev", "egsingle")
        df = DataFrame(math=Float64.(e.Math), year=Float64.(e.Year), child=string.(e.ChildId),
            school=string.(e.SchoolId), retained=string.(e.Retained), female=string.(e.Female),
            black=string.(e.Black), hispanic=string.(e.Hispanic), lowinc=Float64.(e.LowInc),
            mobility=Float64.(e.Mobility), size=Float64.(e.Size))
        df.grade = string.(df.year)            # grade-specific means
        df.year2 = df.year .^ 2
        return df
    elseif name == :kb07
        df = DataFrame(MixedModels.dataset(:kb07))
        df.lrt = log.(df.rt_trunc)
        return df
    elseif name == :fggk21
        df = DataFrame(MixedModels.dataset(:fggk21))
        df = filter(r -> r.Test == "Run", df)
        df.age_c = df.age .- 8.5
        if nrow(df) > n_max
            df = df[sort(randperm(Xoshiro(seed), nrow(df))[1:n_max]), :]
        end
        return df
    elseif name == :radon
        return load_radon()
    end
    throw(ArgumentError("unknown data set :$name"))
end


const RADON_URL = "https://raw.githubusercontent.com/pymc-devs/pymc-examples/main/examples/data/srrs2.dat"

"The EPA radon survey (all areas), downloaded once to data/exp_raw/radon/srrs2.dat."
function load_radon()
    file = datadir("exp_raw", "radon", "srrs2.dat")

    if !isfile(file)
        mkpath(dirname(file))
        Downloads.download(RADON_URL, file)
    end

    df = CSV.read(file, DataFrame; normalizenames=true, stripwhitespace=true)
    df = filter(r -> r.floor in (0, 1), df)
    return DataFrame(lradon=log.(max.(df.activity, 0.1)), floor=Float64.(df.floor),
        state=string.(df.state), county=string.(df.state, "_", df.cntyfips))
end


"""
    APPLICATIONS

For every data set the models to test, from the simplest to the richest, as
`label => formula`. For kb07 the fixed part `spkr * prec * load` is the full factorial of the
three experimental factors (the data have no other covariates), so the sequence enriches the
random part only: the item slope of `prec` (the published model), the subject slope, the slopes
of all factors by item, and the maximal model with zero correlations.
"""
const APPLICATIONS = Dict(
    :egsingle => [
        "intercepts" => @formula(math ~ 1 + year + (1 | child) + (1 | school)),
        "slopes" => @formula(math ~ 1 + year + (1 + year | child) + (1 + year | school)),
        "slopes + year²" => @formula(math ~ 1 + year + year2 + (1 + year | child) + (1 + year | school)),
        "grade means + covariates" => @formula(math ~ 1 + grade + retained + female + black + hispanic + lowinc +
                                                      mobility + size + (1 + year | child) + (1 + year | school)),
        "grade × race + covariates" => @formula(math ~ 1 + grade * (black + hispanic) + retained + female + lowinc +
                                                       mobility + size + (1 + year | child) + (1 + year | school)),
        "… + child curvature" => @formula(math ~ 1 + grade * (black + hispanic) + retained + female + lowinc +
                                                 mobility + size + (1 + year + year2 | child) + (1 + year | school)),
    ],
    :kb07 => [
        "intercepts" => @formula(lrt ~ 1 + spkr * prec * load + (1 | subj) + (1 | item)),
        "item slope" => @formula(lrt ~ 1 + spkr * prec * load + (1 | subj) + (1 + prec | item)),
        "subject and item slopes" => @formula(lrt ~ 1 + spkr * prec * load + (1 + prec | subj) + (1 + prec | item)),
        "item slopes, all factors" => @formula(lrt ~ 1 + spkr * prec * load + (1 | subj) + (1 + spkr + prec + load | item)),
        "maximal, zero correlations" => @formula(lrt ~ 1 + spkr * prec * load + zerocorr(1 + spkr * prec * load | subj) +
                                                        zerocorr(1 + spkr * prec * load | item)),
    ],
    :fggk21 => [
        "intercepts" => @formula(zScore ~ 1 + age_c * Sex + (1 | School) + (1 | Cohort)),
        "school slope" => @formula(zScore ~ 1 + age_c * Sex + (1 + age_c | School) + (1 | Cohort)),
    ],
    :radon => [
        "intercepts" => @formula(lradon ~ 1 + floor + (1 | state) + (1 | county)),
        "state slope" => @formula(lradon ~ 1 + floor + (1 + floor | state) + (1 | county)),
        "county slope" => @formula(lradon ~ 1 + floor + (1 | state) + (1 + floor | county)),
        "county and state slopes" => @formula(lradon ~ 1 + floor + (1 + floor | state) + (1 + floor | county)),
    ],
)

const EFFECTS_CODING = Dict{Symbol,Dict{Symbol,Any}}(:kb07 => Dict(:spkr => EffectsCoding(), :prec => EffectsCoding(), :load => EffectsCoding()),
    :fggk21 => Dict(:Sex => EffectsCoding()))


"""
    gof_table(fm; n_p=1000, λs=SCALES, relative=true, seed=1) -> (DataFrame, GOF)

The Monte Carlo p-values (KS and CvM, `(1 + #{T# ≥ T})/(B + 1)`) of the `F`, `O` and `O_l`
tests of the fitted model `fm` for every smoothing scale of `λs` (`weights`: `indicator`,
`c=…`) and for the data-driven scales (`adaptive`, `minp`, with the selected multipliers
`c_sel_KS`, `c_sel_CvM`), with `O_l` named after its grouping factor, and the `GOF` object (for
plotting the processes).
"""
function gof_table(fm::LinearMixedModel; n_p=1000, λs=SCALES, relative=true, seed=1)
    Random.seed!(seed)
    g = gof(projection_model(fm), n_p, λs; relative, processes=true)
    labels = ["F"; "O"; ["O_" * string(rt.trm.sym) for rt in fm.reterms]]
    rows = DataFrame(process=String[], weights=String[], KS=Float64[], CvM=Float64[], c_sel_KS=Float64[], c_sel_CvM=Float64[])

    for (k, λ) in enumerate(λs), (j, lab) in enumerate(labels)
        push!(rows, (lab, weights_label(λ, relative), g.p_vals[1, j, k], g.p_vals[2, j, k], NaN, NaN))
    end

    if !isempty(GOFLMM.finite_scales(g))
        for (j, lab) in enumerate(labels)
            k1, k2 = g.k_adapt[1, j], g.k_adapt[2, j]
            push!(rows, (lab, "adaptive", g.p_adapt[1, j], g.p_adapt[2, j], k1 > 0 ? λs[k1] : NaN, k2 > 0 ? λs[k2] : NaN))
            k1, k2 = g.k_minp[1, j], g.k_minp[2, j]
            push!(rows, (lab, "minp", g.p_minp[1, j], g.p_minp[2, j], k1 > 0 ? λs[k1] : NaN, k2 > 0 ? λs[k2] : NaN))
        end
    end

    return rows, g
end


"""
    run_application(name; n_p=1000, λs=SCALES, relative=true, n_max=typemax(Int)) -> (DataFrame, Dict)

Fit every model of the application `name` by ML and apply the tests; one row per model, process
and smoothing scale with the p-values, the log-likelihood, the number of parameters and the
fitting and testing times. The `GOF` objects (per model label) are returned as the second value.
"""
function run_application(name::Symbol; n_p=1000, λs=SCALES, relative=true, n_max=typemax(Int))
    df = load_dataset(name; n_max)
    rows = DataFrame[]
    gofs = Dict{String,Any}()

    for (label, f) in APPLICATIONS[name]
        t_fit = @elapsed fm = fit(MixedModel, f, df; contrasts=get(EFFECTS_CODING, name, Dict{Symbol,Any}()), progress=false)
        t_gof = @elapsed (tab, g) = gof_table(fm; n_p, λs, relative)
        tab.model .= label
        tab.loglik .= loglikelihood(fm)
        tab.dof .= dof(fm)
        tab.singular .= issingular(fm)
        tab.n .= nobs(fm)
        tab.t_fit .= t_fit
        tab.t_gof .= t_gof
        push!(rows, tab)
        gofs[label] = g
    end

    return reduce(vcat, rows), gofs
end


"""
    projected_residuals(fm) -> NamedTuple

Standardized projected residuals of a fitted model, `e_i = (R y)_i / (σ̂ √R_ii)` with `R` the
orthogonal projection onto col[X, Z]^⊥ (dense; for data sets of a few thousand observations) and
`R_ii` its diagonal, in the package's observation order, with `Rii`, `r = n − rank[X, Z]`, the
radial factor `d = ‖R y‖/(σ̂ √r)`, `n`, `rank_XZ` and `σ`.
"""
function projected_residuals(fm::LinearMixedModel)
    lmm = GOFLMM.LMM(fm)
    X, y, σ = lmm.X, lmm.y, lmm.σ
    Z = GOFLMM.get_Z(lmm.ran_efs, lmm.col_starts)
    F = svd([X Z])
    tol = maximum(F.S) * maximum(size(Z)) * eps(Float64)
    k = count(>(tol), F.S)
    U = F.U[:, 1:k]
    Ry = y - U * (U' * y)
    Rii = 1 .- vec(sum(abs2, U; dims=2))
    n = length(y)
    return (; e=Ry ./ (σ .* sqrt.(Rii)), Rii, r=n - k, d=norm(Ry) / (σ * sqrt(n - k)), n, rank_XZ=k, σ)
end
