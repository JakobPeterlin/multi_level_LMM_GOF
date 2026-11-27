## Publication figures (AlgebraOfGraphics + CairoMakie). Included by scripts/analyse.jl after
## `using CairoMakie, AlgebraOfGraphics, LaTeXStrings`; not part of the module (workers do not
## need Makie).
#
# Processes are identified by a fixed colour AND marker (F, O, O_1, O_2, O_3 always get the same
# ones), so that the figures remain readable in grey scale and for colour-blind readers.

const PROCESS_COLORS = ["F" => "#2a78d6", "O" => "#eb6834", "O_1" => "#1baf7a", "O_2" => "#eda100", "O_3" => "#e87ba4"]
const PROCESS_MARKERS = ["F" => :circle, "O" => :rect, "O_1" => :utriangle, "O_2" => :diamond, "O_3" => :dtriangle]
const PROCESS_LATEX = ["F" => L"F", "O" => L"O", "O_1" => L"O_1", "O_2" => L"O_2", "O_3" => L"O_3"]

"Figure width in points (a 6.3 in text width) and the base theme."
const TEXTWIDTH = 372          # text width of the sn-jnl class in pt, so that fonts keep their size in the manuscript

function publication_theme()
    return merge(theme_latexfonts(), Theme(
        fontsize=9,
        Axis=(xgridcolor=(:black, 0.08), ygridcolor=(:black, 0.08), xminorgridvisible=false,
            topspinevisible=false, rightspinevisible=false, spinewidth=0.6,
            xtickwidth=0.6, ytickwidth=0.6, titlesize=9, titlefont=:regular, xlabelsize=9, ylabelsize=9),
        Lines=(linewidth=1.5,),
        Scatter=(markersize=6, strokewidth=0),
        ScatterLines=(linewidth=1.5, markersize=6, strokewidth=0),
        Legend=(framevisible=false, labelsize=9, titlesize=9, patchsize=(14, 8)),
    ))
end

"Short facet titles."
const HYPOTHESIS_SHORT = Dict(:H0 => L"H_0", :fixed => L"x_1^2", :slope1 => "slope 1",
    :slope2 => "slope 2", :slopes => "slopes 1, 2", :fixed_slope1 => L"x_1^2\text{ + slope 1}",
    :omit2 => "level 2", :omit3 => "level 3")
const DESIGN_SHORT = Dict(:single => "one level", :nested => "nested", :crossed => "crossed",
    :finite => "5 centres", :three => "three levels")
const HYPOTHESES_ALL = [:H0, :fixed, :slope1, :slope2, :slopes, :fixed_slope1, :omit2, :omit3]

hyp_label(h) = HYPOTHESIS_SHORT[h]
design_label(d) = DESIGN_SHORT[d]

"Short labels of the smoothing scales: ∞, data-driven, or the multiplier c (the absolute λ for the first run)."
function weights_short(w)
    w == "indicator" && return "∞"
    w == "adaptive" && return "data-driven"
    w == "minp" && return "min-p"
    kind, val = split(w, '=')
    return kind == "c" ? String(val) : "λ=" * String(val)
end

"Figure title fragment of a smoothing scale."
weights_title(w) = w == "indicator" ? "λ = ∞" : w == "adaptive" ? "data-driven λ" : w == "minp" ? "data-driven λ (min-p)" :
                   (startswith(w, "c=") ? "λ = $(split(w, '=')[2])/I" : w)

"The scales in the order of the sensitivity figures: the multipliers increasing, then ∞, then the data-driven scale."
scales_axis_order(ws) = sort(unique(ws); by=w -> w == "indicator" ? 1e30 : w == "adaptive" ? 1e31 : w == "minp" ? 1e32 : parse(Float64, split(w, '=')[2]))

present(pairs_, values) = filter(p -> first(p) in values, pairs_)

# `renamer` keeps the fixed process order, so the palettes are the fixed colours and markers of
# the processes present, in that order (every figure contains H0, hence all processes up to L)
function process_scales(df; markers::Bool=true, extra...)
    procs = unique(df.process)
    color = (; palette=last.(present(PROCESS_COLORS, procs)))
    marker = markers ? (; Marker=(; palette=last.(present(PROCESS_MARKERS, procs)))) : (;)
    return scales(; Color=color, marker..., extra...)
end

process_mapping(df) = mapping(color=:process => renamer(present(PROCESS_LATEX, unique(df.process))) => "process")
marker_mapping(df) = mapping(marker=:process => renamer(present(PROCESS_LATEX, unique(df.process))) => "process")

"Lines and markers, the process encoded by colour and (on the markers) by shape."
lines_and_markers(df) = visual(Lines) + marker_mapping(df) * visual(Scatter)

nticks(ns) = (ns, [n >= 1000 ? "$(n ÷ 1000)k" : string(n) for n in ns])

"""
    save_figure(fig, dir, name; png=get(ENV, "GOFLMM_PNG", "0") == "1") -> Vector{String}

Save `fig` as the vector figure `dir/name.pdf` and, with `png = true` (or the environment variable
`GOFLMM_PNG=1` for every script), also as a raster copy `dir/name.png` for a quick look. PDF only by
default: for the line figures of the simulation study it is 3.5–6 times smaller than the PNG.
"""
function save_figure(fig, dir, name; png::Bool=get(ENV, "GOFLMM_PNG", "0") == "1")
    mkpath(dir)
    files = [joinpath(dir, "$name.pdf")]
    save(files[1], fig; pt_per_unit=1)
    if png
        push!(files, joinpath(dir, "$name.png"))
        save(files[2], fig; px_per_unit=3)
    end
    return files
end


"Draw the level α (dashed by default) and, if `se > 0`, the band α ± 2 se into every axis of an AoG grid."
function reference_lines!(grid, α; se=0.0, color=(:black, 0.55), linestyle=:dash, linewidth=0.8)
    for ae in grid
        ax = ae.axis
        ax isa Axis || continue

        if isempty(ae.entries)          # a hypothesis not defined for this design
            hidedecorations!(ax)
            hidespines!(ax)
            continue
        end

        se > 0 && hspan!(ax, α - 2se, α + 2se; color=(:black, 0.08))
        hlines!(ax, α; color, linestyle, linewidth)
    end
end

rate_axis(ns; ymax=1.0) = (xscale=log2, xticks=nticks(ns), limits=(nothing, (0, ymax)), xticklabelrotation=π / 4,
    yticks=ymax < 0.5 ? (0:0.05:ymax) : (0:0.25:1),
    xlabel=L"number of observations $n$", ylabel="rejection rate")

function legend_below!(fig, grid, row)
    legend!(fig[row, :], grid; orientation=:horizontal, titleposition=:left, tellheight=true, tellwidth=false)
end


"""
    size_figure(rates; weights="indicator")

Empirical size under H0 against n for one smoothing scale: one column per design, one row per
statistic, the level α (dashed) and the band α ± 2 Monte Carlo standard errors (shaded).
"""
function size_figure(rates::DataFrame; weights="indicator")
    df = filter(r -> r.hypothesis == :H0 && r.weights == weights, rates)
    α = first(df.α)
    se = sqrt(α * (1 - α) / maximum(df.reps))
    ns = sort(unique(df.n))
    designs = filter(in(unique(df.design)), DESIGNS)
    plt = data(df) * mapping(:n, :rate) * process_mapping(df) *
          mapping(col=:design => renamer([d => design_label(d) for d in designs]), row=:statistic => sorter(["KS", "CvM"])) *
          lines_and_markers(df)
    ymax = max(0.12, maximum(df.rate) + 0.01)
    fig = Figure(size=(TEXTWIDTH, 0.5TEXTWIDTH))
    grid = draw!(fig[1, 1], plt, process_scales(df); axis=rate_axis(ns; ymax))
    reference_lines!(grid, α; se)
    legend_below!(fig, grid, 2)
    Label(fig[0, :], weights_title(weights); fontsize=9, halign=:left, tellwidth=false)
    return fig
end


"""
    power_figure(rates, design; weights="indicator", statistic="CvM", ncols=4)

Rejection rates against n for all hypotheses of one design (H0 first), one panel each.
"""
function power_figure(rates::DataFrame, design::Symbol; weights="indicator", statistic="CvM", ncols=4)
    df = filter(r -> r.design == design && r.weights == weights && r.statistic == statistic, rates)
    hyps = filter(in(unique(df.hypothesis)), HYPOTHESES[design])
    ns = sort(unique(df.n))
    plt = data(df) * mapping(:n, :rate) * process_mapping(df) *
          mapping(layout=:hypothesis => renamer([h => hyp_label(h) for h in hyps])) * lines_and_markers(df)
    nrows = cld(length(hyps), ncols)
    fig = Figure(size=(TEXTWIDTH, (0.12 + 0.28nrows) * TEXTWIDTH))
    grid = draw!(fig[1, 1], plt, process_scales(df; Layout=(; palette=wrapped(cols=ncols))); axis=rate_axis(ns))
    reference_lines!(grid, first(df.α))
    legend_below!(fig, grid, 2)
    Label(fig[0, :], "$(DESIGN_LABELS[design]), $statistic, $(weights_title(weights))"; fontsize=9, halign=:left, tellwidth=false)
    return fig
end


"""
    overview_figure(rates; weights="indicator", statistic="CvM")

Power against n for every design (rows) and alternative (columns) with one smoothing scale:
the main figure. Panels of alternatives that are not defined for a design stay empty.
"""
function overview_figure(rates::DataFrame; weights="indicator", statistic="CvM")
    df = filter(r -> r.hypothesis != :H0 && r.weights == weights && r.statistic == statistic, rates)
    designs = filter(in(unique(df.design)), DESIGNS)
    hyps = filter(in(unique(df.hypothesis)), HYPOTHESES_ALL)
    ns = sort(unique(df.n))
    plt = data(df) * mapping(:n, :rate) * process_mapping(df) *
          mapping(row=:design => renamer([d => design_label(d) for d in designs]),
              col=:hypothesis => renamer([h => hyp_label(h) for h in hyps])) * lines_and_markers(df)
    fig = Figure(size=(TEXTWIDTH, (0.1 + 0.2length(designs)) * TEXTWIDTH))
    grid = draw!(fig[1, 1], plt, process_scales(df);
        axis=merge(rate_axis(ns), (xticklabelsize=7, yticklabelsize=7, xticks=nticks(filter(in(ns), MARKED_NS)))))
    reference_lines!(grid, first(df.α))
    legend_below!(fig, grid, 2)
    return fig
end


"""
    scales_figure(rates; n, statistic="CvM")

Sensitivity to the smoothing scale at `n` observations: the rejection rates of every alternative
(columns) and design (rows) against the scale, from the smallest multiplier c to the indicator
weights (∞) and the data-driven scale.
"""
function scales_figure(rates::DataFrame; n::Integer, statistic="CvM")
    df = filter(r -> r.hypothesis != :H0 && r.n == n && r.statistic == statistic, rates)
    (isempty(df) || length(unique(df.weights)) < 2) && return nothing
    order = scales_axis_order(df.weights)
    designs = filter(in(unique(df.design)), DESIGNS)
    hyps = filter(in(unique(df.hypothesis)), HYPOTHESES_ALL)
    plt = data(df) * mapping(:weights => renamer([w => weights_short(w) for w in order]) => "smoothing scale (c, with λ = c/I)", :rate) *
          process_mapping(df) *
          mapping(row=:design => renamer([d => design_label(d) for d in designs]),
              col=:hypothesis => renamer([h => hyp_label(h) for h in hyps])) *
          marker_mapping(df) * visual(ScatterLines)
    fig = Figure(size=(TEXTWIDTH, (0.12 + 0.2length(designs)) * TEXTWIDTH))
    grid = draw!(fig[1, 1], plt, process_scales(df);
        axis=(limits=(nothing, (0, 1)), yticks=0:0.25:1, xticklabelrotation=π / 4, xticklabelsize=7, yticklabelsize=7,
            ylabel="rejection rate"))
    reference_lines!(grid, first(df.α))
    legend_below!(fig, grid, 2)
    Label(fig[0, :], "$statistic, n = $n"; fontsize=9, halign=:left, tellwidth=false)
    return fig
end


"""
    pvalue_figure(nullp; weights="indicator", statistic="CvM")

Empirical distribution functions of the p-values under H0 at the largest n against the uniform
distribution function (dashed diagonal), one panel per design. `nullp` is the summary
`null_pvalue_ecdf` (the distribution functions on a grid of p), so that the figure does not need
the p-values of the replicates. Returns `nothing` when the summary has no such cell.
"""
function pvalue_figure(nullp::DataFrame; weights="indicator", statistic="CvM")
    df = filter(r -> r.weights == weights && r.statistic == statistic, nullp)
    isempty(df) && return nothing
    n = first(df.n)
    origin = unique(select(df, :design, :n, :weights, :statistic, :process, :reps))      # every curve starts at (0, 0)
    origin.p .= 0.0
    origin.ecdf .= 0.0
    df = sort!(vcat(df, origin; cols=:union), [:design, :process, :p])
    designs = filter(in(unique(df.design)), DESIGNS)
    plt = data(df) * mapping(:p => L"$p$-value", :ecdf) * process_mapping(df) *
          mapping(col=:design => renamer([d => design_label(d) for d in designs])) * visual(Lines; linewidth=1.2)
    fig = Figure(size=(TEXTWIDTH, 0.5TEXTWIDTH))
    grid = draw!(fig[1, 1], plt, process_scales(df; markers=false);
        axis=(limits=((0, 1), (0, 1)), ylabel="empirical d.f.", aspect=1, xticks=[0, 0.5, 1]))

    for ae in grid
        ae.axis isa Axis && lines!(ae.axis, [0, 1], [0, 1]; color=(:black, 0.55), linestyle=:dash, linewidth=0.8)
    end

    legend_below!(fig, grid, 2)
    Label(fig[0, :], "$statistic, n = $n, $(weights_title(weights))"; fontsize=9, halign=:left, tellwidth=false)
    return fig
end


"""
    selection_figure(sel; weights="adaptive", process="O", statistic="CvM")

The multipliers c selected by a data-driven rule: stacked shares against n, one panel per
design (rows) and hypothesis (columns), for one process and statistic.
"""
function selection_figure(sel::DataFrame; weights="adaptive", process="O", statistic="CvM")
    df = filter(r -> r.weights == weights && r.process == process && r.statistic == statistic, sel)
    isempty(df) && return nothing
    cs = sort(unique(df.c_sel))
    clabel(c) = @sprintf("%g", c)
    nlabel(n) = n >= 1000 ? "$(n ÷ 1000)k" : string(n)
    ns = sort(unique(df.n))
    df = transform(df, :c_sel => ByRow(clabel) => :c, :n => ByRow(nlabel) => :nl)
    designs = filter(in(unique(df.design)), DESIGNS)
    hyps = filter(in(unique(df.hypothesis)), HYPOTHESES_ALL)
    greys = ["#c7d4e2", "#8fa8c4", "#4d6f99", "#1d3a5f", "#0b1a2e"][1:min(5, length(cs))]
    plt = data(df) * mapping(:nl => sorter(nlabel.(ns)) => L"n", :share, color=:c => sorter(clabel.(cs)) => L"c", stack=:c => sorter(clabel.(cs))) *
          mapping(row=:design => renamer([d => design_label(d) for d in designs]),
              col=:hypothesis => renamer([h => hyp_label(h) for h in hyps])) * visual(BarPlot)
    fig = Figure(size=(TEXTWIDTH, (0.12 + 0.2length(designs)) * TEXTWIDTH))
    grid = draw!(fig[1, 1], plt, scales(; Color=(; palette=greys));
        axis=(limits=(nothing, (0, 1)), yticks=0:0.5:1, xticklabelrotation=π / 4, xticklabelsize=7, yticklabelsize=7,
            ylabel="share of replicates"))

    for ae in grid
        ax = ae.axis
        ax isa Axis && isempty(ae.entries) && (hidedecorations!(ax); hidespines!(ax))
    end

    legend_below!(fig, grid, 2)
    Label(fig[0, :], "selected multiplier ($(weights_title(weights))), process $process, $statistic"; fontsize=9, halign=:left, tellwidth=false)
    return fig
end


"""
    make_figures(rates, nullp, sel, config; dir=plotsdir(config.name))

Write the figures of a run (PDF; PNG copies with `GOFLMM_PNG=1`) from its summaries (rejection
rates, the null p-value distribution functions `nullp` of `null_pvalue_ecdf`, selected scales):
for the indicator weights and the data-driven scale the size figure, the power overview and the
per-design power figures (KS and CvM) and the p-value distributions under H0 (skipped when
`nullp` is empty); the sensitivity to the scale at n = 4000 and 16,000; and the selected
multipliers. Returns the file names.
"""
function make_figures(rates::DataFrame, nullp::DataFrame, sel::DataFrame, config; dir=plotsdir(config.name))
    files = String[]
    ws = weights_order(rates.weights)
    main = filter(in(("indicator", "adaptive", "minp")), ws)
    isempty(main) && (main = ws[1:1])
    has(f) = any(f, eachrow(rates))

    with_theme(publication_theme()) do
        for w in main
            tag = weights_tag(w)
            has(r -> r.hypothesis == :H0 && r.weights == w) && append!(files, save_figure(size_figure(rates; weights=w), dir, "size_$tag"))

            for statistic in ("KS", "CvM")
                has(r -> r.hypothesis != :H0 && r.weights == w) &&
                    append!(files, save_figure(overview_figure(rates; weights=w, statistic), dir, "power_overview_$(tag)_$statistic"))

                for d in config.designs
                    has(r -> r.design == d && r.weights == w) || continue
                    append!(files, save_figure(power_figure(rates, d; weights=w, statistic), dir, "power_$(d)_$(tag)_$statistic"))
                end

                fig = isempty(nullp) ? nothing : pvalue_figure(nullp; weights=w, statistic)
                fig === nothing || append!(files, save_figure(fig, dir, "pvalues_H0_$(tag)_$statistic"))
            end
        end

        if length(ws) > 1
            ns = filter(in(unique(rates.n)), [4000, 16000])
            isempty(ns) && (ns = [maximum(rates.n)])

            for statistic in ("KS", "CvM"), n in ns
                fig = scales_figure(rates; n, statistic)
                fig === nothing || append!(files, save_figure(fig, dir, "scales_$(statistic)_n=$n"))
            end
        end

        if !isempty(sel)
            for w in weights_order(sel.weights), process in ("F", "O"), statistic in ("KS", "CvM")
                fig = selection_figure(sel; weights=w, process, statistic)
                fig === nothing || append!(files, save_figure(fig, dir, "selected_scale_$(weights_tag(w))_$(process)_$statistic"))
            end
        end
    end

    return files
end


"""
    process_frame(g, labels, ks; rule="") -> DataFrame

The processes of a `GOF` result (computed with `processes = true`) in long format, one row per
ordering value: the process label, the rule label `rule`, the ordering value `t`, the primary path
`W` and the pointwise 2.5% and 97.5% quantiles `lo`, `hi` of the secondary paths, each process at
its smoothing scale `ks[j]` (an index into `g.λs`); `step` marks indicator-weight paths.
"""
function process_frame(g, labels, ks; rule="")
    procs = [g.procsF, g.procsO, g.procsO_ls...]
    df = DataFrame(process=String[], rule=String[], t=Float64[], W=Float64[], lo=Float64[], hi=Float64[], step=Bool[])

    for (j, (pr, lab)) in enumerate(zip(procs, labels))
        k = ks[j]
        W = GOFLMM.paths(pr, k)
        step = !GOFLMM.is_band(pr.smoothers[k])

        for i in axes(W, 1)
            ref = view(W, i, 2:size(W, 2))
            push!(df, (lab, rule, pr.y[i], W[i, 1], quantile(ref, 0.025), quantile(ref, 0.975), step))
        end
    end

    return df
end

"The layers of a process figure: the secondary band (grey), the primary path (black: steps for indicator weights)."
function process_layers(df)
    plt = data(df) * mapping(:t => "fitted value", :lo => L"\hat{W}(t)", :hi) * visual(Band; color=(:black, 0.12))
    smooth, steps = filter(r -> !r.step, df), filter(r -> r.step, df)
    isempty(smooth) || (plt += data(smooth) * mapping(:t => "fitted value", :W => L"\hat{W}(t)") * visual(Lines; color=:black, linewidth=0.9))
    isempty(steps) || (plt += data(steps) * mapping(:t => "fitted value", :W => L"\hat{W}(t)") * visual(Stairs; step=:post, color=:black, linewidth=0.9))
    return plt
end

process_names(labels) = [lab => process_title(lab) for lab in labels]

function zero_lines!(grid)
    for ae in grid
        ae.axis isa Axis && hlines!(ae.axis, 0; color=(:black, 0.4), linewidth=0.6)
    end
end

"""
    process_figure(g, labels; title="", ncols=length(labels), ks=ones(Int, length(labels)))

The primary processes of a `GOF` result (black) against the pointwise 2.5% and 97.5% quantiles
of the secondary processes (shaded), one panel per process at its smoothing scale `ks[j]` (an
index into `g.λs`); `labels` are the processes (`F`, `O`, `O_<grouping factor>`). Every panel
has its own axes.
"""
function process_figure(g, labels; title="", ncols=length(labels), ks=ones(Int, length(labels)))
    df = process_frame(g, labels, ks)
    plt = process_layers(df) * mapping(layout=:process => renamer(process_names(labels)))
    nrows = cld(length(labels), ncols)
    fig = Figure(size=(TEXTWIDTH, (0.08 + 0.3nrows) * TEXTWIDTH))
    grid = draw!(fig[1, 1], plt, scales(Layout=(; palette=wrapped(cols=ncols)));
        axis=(xticks=WilkinsonTicks(2; k_min=2, k_max=2),), facet=(; linkxaxes=:none, linkyaxes=:none))
    zero_lines!(grid)
    Label(fig[1, 0], L"\hat{W}(t)"; rotation=π / 2, tellheight=false)
    isempty(title) || Label(fig[0, :], title; fontsize=10, halign=:left, tellwidth=false)
    return fig
end

"""
    process_rules_figure(g, labels, rules; title="")

Fig. 2 of the paper: the processes of a `GOF` result (columns) under several smoothing rules
(rows), `rules` a vector of `row label => ks` with `ks` the scale index of every process.
"""
function process_rules_figure(g, labels, rules::AbstractVector{<:Pair}; title="")
    df = reduce(vcat, [process_frame(g, labels, ks; rule) for (rule, ks) in rules])
    plt = process_layers(df) * mapping(row=:rule => sorter(first.(rules)), col=:process => renamer(process_names(labels)))
    fig = Figure(size=(TEXTWIDTH, (0.1 + 0.27length(rules)) * TEXTWIDTH))
    grid = draw!(fig[1, 1], plt; axis=(xticks=WilkinsonTicks(2; k_min=2, k_max=2),), facet=(; linkxaxes=:none, linkyaxes=:none))
    zero_lines!(grid)
    Label(fig[1, 0], L"\hat{W}(t)"; rotation=π / 2, tellheight=false)
    isempty(title) || Label(fig[0, :], title; fontsize=10, halign=:left, tellwidth=false)
    return fig
end

process_title(lab) = lab in ("F", "O") ? latexstring(lab) : latexstring("O_{\\mathrm{", replace(lab[3:end], "_" => "\\_"), "}}")


"""
    qq_figure(q, e; ylabel, title="")

Normal quantile–quantile plot of the sorted standardised residuals `e` against the standard normal
quantiles `q` (computed by the caller), with the identity line (dashed).
"""
function qq_figure(q, e; ylabel=L"(R\,y)_i / (\hat\sigma \sqrt{R_{ii}})", title="", lim=nothing)
    lim = something(lim, ceil(max(maximum(abs, q), maximum(abs, e)) + 0.1; digits=0))
    xlabel = "standard normal quantiles"
    plt = data((x=[-lim, lim], y=[-lim, lim])) * mapping(:x => xlabel, :y => ylabel) *
          visual(Lines; color=(:black, 0.45), linewidth=0.8, linestyle=:dash) +
          data((q=q, e=e)) * mapping(:q => xlabel, :e => ylabel) * visual(Scatter; color=(:black, 0.55), markersize=3.5)
    fig = Figure(size=(0.55TEXTWIDTH, 0.55TEXTWIDTH))
    draw!(fig[1, 1], plt; axis=(aspect=1, limits=((-lim, lim), (-lim, lim)), title))
    return fig
end


## Figures of the paper with several rules in one panel: processes by colour and marker (as in
## every other figure), rules by line style (indicator weights dashed, a data-driven scale solid).

const RULE_LABELS = ["indicator" => "indicator weights", "minp" => "data-driven scale",
    "adaptive" => "standardised maximum"]
const RULE_STYLES = ["indicator" => :dash, "minp" => :solid, "adaptive" => :solid]
"The tick marks of the paper's figures (the sample sizes quoted in the text) and the n with a marker."
const PAPER_NS = [250, 1000, 4000, 16000, 32000]
const PAPER_N_LABELS = ["250", "1k", "4k", "16k", "32k"]   # compact tick labels: at the manuscript width the full numbers touch
const MARKED_NS = [250, 1000, 4000, 16000, 32000]

paper_rate_axis(; rotate=false) = (xscale=log2, xticks=(PAPER_NS, PAPER_N_LABELS), limits=((215, 37000), (-0.03, 1.04)),
    yticks=([0, 0.5, 1], ["0", "0.5", "1"]), xticklabelrotation=rotate ? π / 4 : 0.0,
    xlabel=L"number of observations $n$", ylabel="rejection rate")

"Check that every plotted line of the main study has all eight sample sizes, 5000 replicates and no failures."
function check_paper_rates(df)
    for g in groupby(df, [:design, :hypothesis, :weights, :process, :statistic])
        sort(g.n) == [250 * 2^k for k in 0:7] || error("incomplete line: ", first(g, 1))
        all(==(5000), g.reps) && all(==(0), g.failed) || error("replicates or failures: ", first(g, 1))
    end
end

"Lines (style by rule) and markers at `MARKED_NS`, both coloured by process, for the facets `facet`."
function rules_layers(df, facet)
    rules = filter(in(unique(df.weights)), first.(RULE_LABELS))
    base = mapping(:n, :rate) * process_mapping(df) * facet
    lines = length(rules) > 1 ? mapping(linestyle=:weights => renamer(present(RULE_LABELS, rules)) => "rule") * visual(Lines) : visual(Lines)
    return data(df) * base * lines + data(filter(r -> r.n in MARKED_NS, df)) * base * marker_mapping(df) * visual(Scatter; markersize=5)
end

"The α line (thin, solid, grey: dashed lines are a rule) and a two-row legend below the grid."
function paper_decorations!(fig, grid, α)
    reference_lines!(grid, α; color=(:black, 0.3), linestyle=:solid, linewidth=0.6)
    legend!(fig[2, :], grid; orientation=:horizontal, titleposition=:left, nbanks=2, tellheight=true, tellwidth=false)
end

function rules_scales(df; extra...)
    rules = filter(in(unique(df.weights)), first.(RULE_LABELS))
    length(rules) > 1 || return process_scales(df; extra...)
    return process_scales(df; LineStyle=(; palette=last.(present(RULE_STYLES, rules))), extra...)
end

"""
    paper_main_figure(rates; statistic="CvM", rules=["indicator", "minp"])

Fig. 1 of the paper: six prespecified scenarios (fixed-term detection, slope localisation, an
omitted nested versus an omitted crossed level), every process, both rules, all sample sizes.
"""
function paper_main_figure(rates::DataFrame; statistic="CvM", rules=["indicator", "minp"])
    # titles: the design and the omitted term (MathTeXEngine spaces a colon like a relation)
    panels = [(:nested, :fixed, L"\text{(a) nested, }x_1^2"), (:nested, :slope1, "(b) nested, subject slope"),
        (:nested, :slope2, "(c) nested, cluster slope"), (:crossed, :fixed, L"\text{(d) crossed, }x_1^2"),
        (:nested, :omit2, "(e) nested, cluster level"), (:crossed, :omit2, "(f) crossed, item level")]
    df = reduce(vcat, [transform!(filter(r -> r.design == d && r.hypothesis == h && r.statistic == statistic && r.weights in rules, rates),
        [] => (() -> k) => :panel) for (k, (d, h, _)) in enumerate(panels)])
    check_paper_rates(df)
    facet = mapping(layout=:panel => renamer([k => title for (k, (_, _, title)) in enumerate(panels)]))
    fig = Figure(size=(TEXTWIDTH, 0.74TEXTWIDTH))
    grid = draw!(fig[1, 1], rules_layers(df, facet), rules_scales(df; Layout=(; palette=wrapped(cols=3))); axis=paper_rate_axis(; rotate=true))
    paper_decorations!(fig, grid, first(df.α))
    return fig
end

"""
    paper_overview_figure(rates; statistic="CvM", rules=["indicator", "minp"])

Figs. S1–S3 of the Supplementary Information: every design (rows) and alternative (columns; the
omission of the coarsest level in one column), every process, the given rules, all sample sizes.
"""
function paper_overview_figure(rates::DataFrame; statistic="CvM", rules=["indicator", "minp"])
    alts = [:fixed => L"x_1^2", :slope1 => "slope 1", :slope2 => "slope 2", :slopes => "slopes 1, 2",
        :fixed_slope1 => L"x_1^2\text{ + slope 1}", :omit => "level"]
    df = filter(r -> r.hypothesis != :H0 && r.statistic == statistic && r.weights in rules, rates)
    df = transform(df, :hypothesis => ByRow(h -> h in (:omit2, :omit3) ? :omit : h) => :alternative)
    check_paper_rates(df)
    designs = filter(in(unique(df.design)), DESIGNS)
    facet = mapping(row=:design => renamer([d => design_label(d) for d in designs]), col=:alternative => renamer(alts))
    fig = Figure(size=(TEXTWIDTH, 1.02TEXTWIDTH))
    grid = draw!(fig[1, 1], rules_layers(df, facet), rules_scales(df);
        axis=merge(paper_rate_axis(; rotate=true), (xticklabelsize=7, yticklabelsize=7, titlesize=8)))
    paper_decorations!(fig, grid, first(df.α))

    for ae in grid
        ae.axis isa Axis && isempty(ae.entries) &&
            text!(ae.axis, 0.5, 0.5; text="not studied", space=:relative, align=(:center, :center), color=(:black, 0.45), fontsize=7)
    end

    length(rules) == 1 && Label(fig[0, :], RULE_LABELS[findfirst(==(rules[1]), first.(RULE_LABELS))][2] * ", " * statistic;
        fontsize=9, halign=:left, tellwidth=false)
    return fig
end
