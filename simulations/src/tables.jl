## LaTeX tables (booktabs) of rejection rates and of the scales selected by the data-driven rule.

const PROCESS_ORDER = ["F", "O", "O_1", "O_2", "O_3"]

latex_process(p) = p in ("F", "O") ? "\$$p\$" : "\$O_{$(last(p))}\$"

"LaTeX of a smoothing-scale label (the `weights` column of the results)."
function latex_weights(w::AbstractString)
    w == "indicator" && return "\$\\lambda=\\infty\$"
    w == "adaptive" && return "data-driven \$\\lambda\$"
    w == "minp" && return "data-driven \$\\lambda\$ (min-\$p\$)"
    kind, val = split(w, '=')
    return kind == "c" ? "\$\\lambda=$(val)/I\$" : "\$\\lambda=$(val)\$"
end

"A file-name tag of a smoothing-scale label: indicator, adaptive, c10, lambda5."
weights_tag(w::AbstractString) = w in ("indicator", "adaptive", "minp") ? String(w) : replace(w, "λ=" => "lambda", "c=" => "c")

const HYPOTHESIS_LATEX = Dict(
    :H0 => "\$H_0\$",
    :fixed => "omitted \$x_1^2\$",
    :slope1 => "omitted slope, level 1",
    :slope2 => "omitted slope, level 2",
    :slopes => "omitted slopes, levels 1, 2",
    :fixed_slope1 => "omitted \$x_1^2\$ and slope, level 1",
    :omit2 => "omitted level 2",
    :omit3 => "omitted level 3",
)

"Plain-text labels made safe for (pdf)LaTeX."
latex_text(s) = replace(s, "×" => "\$\\times\$")

fmt_rate(x) = ismissing(x) ? "--" : @sprintf("%.3f", x)


"""
    latex_rate_table(rates; groupcol, grouplabel, caption, label, statistic, weights, order=nothing)

A booktabs table with a block of rows per value of `groupcol` (in the order `order`) and a
row per n, one column per process, entries the rejection rates of `statistic` with the
smoothing scale `weights`. Missing processes (omitted levels) are `--`.
"""
function latex_rate_table(rates::DataFrame; groupcol::Symbol, grouplabel, caption, label, statistic, weights, order=nothing)
    sub = filter(r -> r.statistic == statistic && r.weights == weights, rates)
    procs = filter(p -> p in sub.process, PROCESS_ORDER)
    io = IOBuffer()
    println(io, "\\begin{table}[htbp]\n\\centering\n\\caption{$caption}\n\\label{$label}")
    println(io, "\\begin{tabular}{ll", "r"^length(procs), "}\n\\toprule")
    println(io, "& \$n\$ & ", join(latex_process.(procs), " & "), " \\\\\n\\midrule")
    groups = unique(sub[!, groupcol])
    order === nothing || (groups = filter(in(groups), order))

    for (i, g) in enumerate(groups)
        gsub = filter(r -> r[groupcol] == g, sub)
        ns = sort(unique(gsub.n))

        for (k, n) in enumerate(ns)
            cells = map(procs) do p
                r = filter(x -> x.n == n && x.process == p, gsub)
                nrow(r) == 1 ? fmt_rate(r.rate[1]) : "--"
            end
            head = k == 1 ? "\\multirow{$(length(ns))}{*}{$(grouplabel(g))}" : ""
            println(io, head, " & ", n, " & ", join(cells, " & "), " \\\\")
        end

        i < length(groups) && println(io, "\\midrule")
    end

    println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
    return String(take!(io))
end


"The scales of a configuration in words, for captions."
function scales_text(config)
    cs = filter(isfinite, first(values(config.λs)))
    config.relative || return "the absolute scales \$\\lambda\\in\\{" * join([@sprintf("%g", c) for c in cs], ", ") * "\\}\$"
    return "\$\\lambda=c/I\$ with \$c\\in\\{" * join([@sprintf("%g", c) for c in cs], ", ") *
           "\\}\$ and \$I\$ the central 90\\% range of the ordering values"
end


"""
    make_tables(rates, config; dir=projectdir("tables", config.name))

Write the LaTeX tables of a run: for every smoothing scale (indicator weights, the data-driven
scale, and every fixed scale) and statistic, the sizes (H0) of all designs and one power table
per design. The tables need `booktabs` and `multirow`. Returns the written file names.
"""
function make_tables(rates::DataFrame, config; dir=projectdir("tables", config.name))
    mkpath(dir)
    files = String[]
    α = first(rates.α)
    reps = maximum(rates.reps)
    se0 = sqrt(α * (1 - α) / reps)
    fitting = config.reml ? "REML" : "ML"

    for statistic in ("KS", "CvM"), w in weights_order(rates.weights)
        tag = "$(weights_tag(w))_$statistic"
        h0 = filter(r -> r.hypothesis == :H0, rates)
        what = w == "adaptive" ? "the data-driven \$\\lambda\$ (standardized maximum over " * scales_text(config) * ")" :
               w == "minp" ? "the data-driven \$\\lambda\$ (smallest \$p\$-value over " * scales_text(config) * ")" :
               w == "indicator" ? "indicator weights (\$\\lambda=\\infty\$)" : "the smoothing scale " * latex_weights(w)

        if !isempty(filter(r -> r.statistic == statistic && r.weights == w, h0))
            tex = latex_rate_table(h0; groupcol=:design, grouplabel=d -> latex_text(DESIGN_LABELS[d]), statistic, weights=w, order=DESIGNS,
                caption="Empirical size of the $statistic tests under \$H_0\$ at level \$\\alpha=$α\$ with $what, " *
                        "$fitting fitting, $reps replicates (Monte Carlo standard error " * @sprintf("%.3f", se0) *
                        ") and \$B=$(config.n_p - 1)\$ secondary processes.",
                label="tab:size-$(config.name)-$tag")
            push!(files, joinpath(dir, "size_$tag.tex"))
            write(files[end], tex)
        end

        for d in config.designs
            alt = filter(r -> r.design == d && r.hypothesis != :H0, rates)
            isempty(filter(r -> r.statistic == statistic && r.weights == w, alt)) && continue
            tex = latex_rate_table(alt; groupcol=:hypothesis, grouplabel=h -> HYPOTHESIS_LATEX[h], statistic, weights=w,
                order=HYPOTHESES[d],
                caption="Rejection rates of the $statistic tests with $what, design: $(latex_text(DESIGN_LABELS[d])), " *
                        "$fitting fitting, \$\\alpha=$α\$, $reps replicates.",
                label="tab:power-$(config.name)-$d-$tag")
            push!(files, joinpath(dir, "power_$(d)_$tag.tex"))
            write(files[end], tex)
        end
    end

    return files
end


"""
    selection_tables(sel, config; dir=projectdir("tables", config.name), n=nothing)

For every data-driven rule and statistic, a table of the shares of the multipliers `c` selected
for the processes `F` and `O`, per design and hypothesis, at `n` observations (default: the
largest n up to 16,000). Returns the written file names.
"""
function selection_tables(sel::DataFrame, config; dir=projectdir("tables", config.name), n=nothing)
    isempty(sel) && return String[]
    mkpath(dir)
    files = String[]
    ns = sort(unique(sel.n))
    n0 = n === nothing ? maximum(filter(<=(16000), ns); init=minimum(ns)) : n
    cs = sort(unique(sel.c_sel))

    for w in weights_order(sel.weights), statistic in ("KS", "CvM")
        sub = filter(r -> r.weights == w && r.statistic == statistic && r.n == n0 && r.process in ("F", "O"), sel)
        isempty(sub) && continue
        rule = w == "minp" ? "smallest \$p\$-value" : "standardized maximum"
        io = IOBuffer()
        println(io, "\\begin{table}[htbp]\n\\centering")
        println(io, "\\caption{Share of the replicates in which the data-driven rule ($rule) selects the multiplier \$c\$ " *
                    "(\$\\lambda=c/I\$) for the $statistic statistic of the \$F\$ and \$O\$ processes at \$n=$n0\$, " *
                    "$(config.reml ? "REML" : "ML") fitting.}")
        println(io, "\\label{tab:selected-$(config.name)-$(weights_tag(w))-$statistic}")
        println(io, "\\begin{tabular}{lll", "r"^length(cs), "}\n\\toprule")
        println(io, "& & process & ", join(["\$c=$(@sprintf("%g", c))\$" for c in cs], " & "), " \\\\\n\\midrule")
        designs = filter(in(unique(sub.design)), DESIGNS)

        for (i, d) in enumerate(designs)
            hyps = filter(in(unique(sub.hypothesis[sub.design.==d])), HYPOTHESES[d])
            nrows = 2length(hyps)
            first_row = true

            for h in hyps, p in ("F", "O")
                r = filter(x -> x.design == d && x.hypothesis == h && x.process == p, sub)
                cells = [(k = findfirst(==(c), r.c_sel); k === nothing ? "0.000" : fmt_rate(r.share[k])) for c in cs]
                head = first_row ? "\\multirow{$nrows}{*}{$(latex_text(DESIGN_LABELS[d]))}" : ""
                hyp = p == "F" ? "\\multirow{2}{*}{$(HYPOTHESIS_LATEX[h])}" : ""
                println(io, head, " & ", hyp, " & \$$p\$ & ", join(cells, " & "), " \\\\")
                first_row = false
            end

            i < length(designs) && println(io, "\\midrule")
        end

        println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
        push!(files, joinpath(dir, "selected_scale_$(weights_tag(w))_$statistic.tex"))
        write(files[end], String(take!(io)))
    end

    return files
end
