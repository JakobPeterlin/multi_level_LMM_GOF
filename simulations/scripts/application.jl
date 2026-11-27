# Data examples: goodness-of-fit tests for a sequence of models per data set, with indicator
# weights, the fixed smoothing scales λ = c/I and the data-driven scale.
#
#   julia +1.12 --project=. -t auto scripts/application.jl [dataset ...] [n_p=1000] [n_max=30000]
#
# Data sets: egsingle, kb07, fggk21, radon (default: all). Writes
# data/exp_pro/application/<dataset>.csv (all scales), tables/application/<dataset>.tex (indicator
# weights and the data-driven scales) and plots/application/<dataset>_<model>_{indicator,adaptive,minp}.pdf (PNG copies with GOFLMM_PNG=1)
# (primary processes with pointwise secondary bands, with indicator weights and at the scales the
# data-driven rules select for the CvM statistic).
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, DataFrames, CSV, Printf, Statistics
using CairoMakie, AlgebraOfGraphics, LaTeXStrings
using GOFLMMSimulations: SCALES, weights_order, weights_label
include(srcdir("plots.jl"))

kv = Dict(Symbol(k) => parse(Int, v) for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='))
names = Symbol.(filter(a -> !occursin('=', a), ARGS))
names = isempty(names) ? [:egsingle, :kb07, :fggk21, :radon] : names
n_p = get(kv, :n_p, 1000)
n_max = get(kv, :n_max, 30_000)

"LaTeX table: two rows per model (indicator weights, data-driven λ), KS and CvM p-values of every process."
function application_table(res, name)
    procs = unique(res.process)
    ws = filter(in(("indicator", "adaptive", "minp")), weights_order(res.weights))
    cs = filter(isfinite, SCALES)
    io = IOBuffer()
    println(io, "\\begin{table}[htbp]\n\\centering")
    println(io, "\\caption{Goodness-of-fit \$p\$-values (KS / CvM, \$B=$(n_p - 1)\$) of the data set \\texttt{$name}, \$n=$(first(res.n))\$, " *
                "with indicator weights (\$\\lambda=\\infty\$) and with the data-driven \$\\lambda\$ selected from " *
                "\$\\{c/I: c = $(join([@sprintf("%g", c) for c in cs], ", "))\\}\$, \$I\$ the central 90\\% range of the ordering values.}")
    println(io, "\\label{tab:application-$name}\n\\begin{tabular}{ll", "c"^length(procs), "}\n\\toprule")
    println(io, "model & weights & ", join(["\$" * (p in ("F", "O") ? p : "O_{\\mathrm{" * replace(p[3:end], "_" => "\\_") * "}}") * "\$" for p in procs], " & "), " \\\\\n\\midrule")

    for (i, m) in enumerate(unique(res.model))
        for (j, w) in enumerate(ws)
            sub = filter(r -> r.model == m && r.weights == w, res)
            cells = [(r = sub[sub.process.==p, :]; nrow(r) == 1 ? @sprintf("%.3f / %.3f", r.KS[1], r.CvM[1]) : "--") for p in procs]
            label = j == 1 ? "\\multirow{$(length(ws))}{*}{" * replace(m, "²" => "\$^2\$", "×" => "\$\\times\$", "…" => "\\dots") * "}" : ""
            wl = w == "indicator" ? "\$\\lambda=\\infty\$" : w == "minp" ? "data-driven, min-\$p\$" : "data-driven"
            println(io, label, " & ", wl, " & ", join(cells, " & "), " \\\\")
        end

        i < length(unique(res.model)) && println(io, "\\midrule")
    end

    println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
    return String(take!(io))
end

"The scales selected by a data-driven rule (`g.k_adapt` or `g.k_minp`, CvM) for every process, as indices into SCALES."
function selected_indices(ksel)
    ks = [max(k, 1) for k in ksel[2, :]]
    cs = [k > 0 ? @sprintf("%g", SCALES[k]) : "-" for k in ksel[2, :]]
    return ks, cs
end

for name in names
    println("\n== ", name)
    res, gofs = run_application(name; n_p, n_max)
    show(select(filter(r -> r.weights in ("indicator", "adaptive"), res), :model, :weights, :process, :KS, :CvM, :c_sel_CvM, :loglik, :dof, :singular, :t_fit, :t_gof);
        allrows=true, truncate=0)
    println()
    mkpath(datadir("exp_pro", "application" * projection_suffix()))
    CSV.write(datadir("exp_pro", "application" * projection_suffix(), "$name.csv"), res)
    mkpath(projectdir("tables", "application" * projection_suffix()))
    write(projectdir("tables", "application" * projection_suffix(), "$name.tex"), application_table(res, name))

    with_theme(publication_theme()) do
        for (label, g) in gofs
            labels = unique(res.process[res.model.==label])
            stem = "$(name)_" * replace(label, r"[^A-Za-z0-9]+" => "_")
            fig = process_figure(g, labels; title="$name: $label, λ = ∞")
            save_figure(fig, plotsdir("application" * projection_suffix()), stem * "_indicator")
            ks, cs = selected_indices(g.k_adapt)
            fig = process_figure(g, labels; title="$name: $label, data-driven λ, standardized maximum (c = $(join(cs, ", ")))", ks)
            save_figure(fig, plotsdir("application" * projection_suffix()), stem * "_adaptive")
            ks, cs = selected_indices(g.k_minp)
            fig = process_figure(g, labels; title="$name: $label, data-driven λ, min-p (c = $(join(cs, ", ")))", ks)
            save_figure(fig, plotsdir("application" * projection_suffix()), stem * "_minp")
        end
    end
end
