## Named-alternative tests on the paper's replicates (configuration `benchmark`, scripts/benchmark.jl):
## tests that know which term is missing, as a benchmark for the omnibus tests. They are computed in a
## second pass over the same data sets (the seed of a replicate is a function of (seed, design, n,
## replicate) only, and the data are the first draws of the stream, so `redraw!` reproduces them).
##
## * `Wald`: the z-test of the coefficient of x₁² in the fitted model augmented by x₁² (two-sided,
##   normal reference), with the fitted random part.
## * `LRT_l`: the likelihood-ratio test (ML) of the fitted model against the fitted model with one more
##   correlated random slope at level l. If the fitted model lacks the design's slope of that level
##   (hypotheses `slope1`, `slope2`, `slopes`, `fixed_slope1`), the omitted slope is added; otherwise
##   (H0, `fixed`) a slope of the other covariate (x₂ at level 1, x₁ at level 2), whose true variance is
##   zero, so that the test has a size there. With k random coefficients at the level before the
##   addition, k + 1 parameters are added (the variance and k covariances) and the boundary-corrected
##   reference is the mixture 0.5 χ²_k + 0.5 χ²_{k+1} (Stram & Lee 1994): 0.5 χ²_1 + 0.5 χ²_2 for an
##   omitted slope added to a random intercept, 0.5 χ²_2 + 0.5 χ²_3 for the spurious slope added to an
##   intercept and a slope. The naive χ²_{k+1} p-value is recorded as well.

const DIST = MixedModels.Distributions
const SM = MixedModels.StatsModels

"Path of the result file of the named tests of a job (next to the test results of the configuration)."
named_file(config, design, hypothesis, n, chunk) =
    datadir("sims", config.name, string(design), string(hypothesis), savename("named", (; n, chunk), "jld2"))

"The data of a replicate as a data frame: `y`, `x1`, `x2`, `x1sq` and the grouping factors `g1`, `g2`, …"
function named_frame(lmd)
    df = DataFrame(y=copy(lmd.y), x1=lmd.X[:, 2], x2=lmd.X[:, 3])
    df.x1sq = df.x1 .^ 2
    for (l, re) in enumerate(lmd.ran_efs)
        re.omit && continue
        df[!, "g$l"] = categorical(copy(re.groups.refs))
    end
    return df
end

"The covariate of a random slope: column 2 of the fixed design is x₁, column 3 is x₂."
slope_name(col) = col == 2 ? :x1 : col == 3 ? :x2 : throw(ArgumentError("no slope covariate in column $col"))

"""
    named_formulas(sc) -> (base, wald, lrt)

The formulas of the fitted model of the scenario `sc` (`base`), of the model augmented by x₁² (`wald`)
and, per level, of the model with one more correlated random slope (`lrt[l]`, a named tuple with the
formula, the added covariate and the number `k` of random coefficients of the level before the
addition; `nothing` for an omitted level or a level without a slope covariate).
"""
function named_formulas(sc)
    t = SM.term
    y, x1, x2, q = t(:y), t(:x1), t(:x2), t(:x1sq)
    fixed = t(1) + x1 + x2
    terms = []
    lrt = Any[]

    for (l, lv) in enumerate(sc.levels)
        if lv.omit
            push!(lrt, nothing)
        elseif length(lv.zcols) == 1                 # intercept-only level of the design (no slope covariate)
            push!(terms, (t(1) | t(Symbol("g$l"))))
            push!(lrt, nothing)
        else
            g = t(Symbol("g$l"))
            own_name = slope_name(lv.zcols[2])
            other_name = own_name == :x1 ? :x2 : :x1
            own, other = t(own_name), t(other_name)
            if lv.kfit == 1                          # the design's slope is omitted from the fit: add it
                push!(terms, (t(1) | g))
                push!(lrt, (l=l, added=string(own_name), k=1, extra=((t(1) + own) | g)))
            else                                     # the fit has the slope: add a spurious one (true variance 0)
                push!(terms, ((t(1) + own) | g))
                push!(lrt, (l=l, added=string(other_name), k=2, extra=((t(1) + own + other) | g)))
            end
        end
    end

    base = y ~ fixed + sum(terms)
    wald = y ~ fixed + q + sum(terms)
    lrts = map(enumerate(lrt)) do (l, spec)
        spec === nothing && return nothing
        others = [terms[j] for j in eachindex(terms) if j != l]
        return (; spec.l, spec.added, spec.k, formula=(y ~ fixed + sum([others; spec.extra])))
    end
    return (; base, wald, lrt=lrts)
end

"The p-value of the boundary-corrected mixture 0.5 χ²_k + 0.5 χ²_{k+1} and the naive χ²_{k+1} p-value."
function boundary_pvalues(T, k)
    p_naive = DIST.ccdf(DIST.Chisq(k + 1), T)
    p_mix = 0.5 * (k == 0 ? (T > 0 ? 0.0 : 1.0) : DIST.ccdf(DIST.Chisq(k), T)) + 0.5 * p_naive
    return p_mix, p_naive
end

"""
    named_tests_job(job) -> DataFrame

The named-alternative tests (see the header of this file) on the replicates `job.reps` of one
scenario, all fitted by ML (`config.reml` must be false). One row per replicate and test (`Wald`,
`LRT_1`, `LRT_2`, …) with the level, the added covariate, `k`, the statistic (`z`, or the
likelihood-ratio statistic clamped at 0), the p-value `p` (two-sided normal, or the boundary
mixture), the naive `p_naive` (χ²_{k+1}; NaN for the Wald test), the singularity of the base and the
augmented fits and the optimizer return values; failures are kept with `p = NaN` and the message in
`status`.
"""
function named_tests_job(job)
    (; config, design, hypothesis, n, reps) = job
    config.reml && throw(ArgumentError("the named tests use ML fits"))
    sc = build_scenario(design, hypothesis, n, config.effects)
    fs = named_formulas(sc)
    lmd = paper_lmm(sc.levels, n, sc.β, sc.σ; mfit=sc.mfit)

    out = (rep=Int[], test=String[], level=Int[], added=String[], k=Int[], stat=Float64[], p=Float64[],
        p_naive=Float64[], singular_base=Bool[], singular_aug=Bool[], ret_base=String[], ret_aug=String[],
        t_fit=Float64[], t_test=Float64[], status=String[])
    push_row!(args...) = foreach(((v, x),) -> push!(v, x), zip(out, args))
    fitml(f, df) = fit(MixedModel, f, df; REML=false, progress=false)

    for r in reps
        Random.seed!(replicate_seed(config.seed, design, n, r))
        redraw!(lmd, sc.levels)                      # the same data set as in run_job
        df = named_frame(lmd)

        try
            t_fit = @elapsed base = fitml(fs.base, df)
            sb, rb = issingular(base), string(base.optsum.returnvalue)

            t_test = @elapsed begin
                aug = fitml(fs.wald, df)
                j = findfirst(==("x1sq"), coefnames(aug))
                z = coef(aug)[j] / stderror(aug)[j]
            end
            push_row!(r, "Wald", 0, "x1sq", 0, z, 2 * DIST.ccdf(DIST.Normal(), abs(z)), NaN, sb, issingular(aug), rb,
                string(aug.optsum.returnvalue), t_fit, t_test, "ok")

            for spec in fs.lrt
                spec === nothing && continue
                t_test = @elapsed begin
                    aug = fitml(spec.formula, df)
                    T = max(objective(base) - objective(aug), 0.0)
                end
                p_mix, p_naive = boundary_pvalues(T, spec.k)
                push_row!(r, "LRT_$(spec.l)", spec.l, spec.added, spec.k, T, p_mix, p_naive, sb, issingular(aug), rb,
                    string(aug.optsum.returnvalue), t_fit, t_test, "ok")
            end
        catch err
            err isa InterruptException && rethrow()
            msg = first(sprint(showerror, err), 300)
            @warn "named tests failed" design hypothesis n r msg
            push_row!(r, "", 0, "", 0, NaN, NaN, NaN, false, false, "", "", NaN, NaN, msg)
        end
    end

    return DataFrame(out)
end

"Run the named tests of a job unless their result file exists; returns the elapsed time (0 if skipped)."
function run_and_save_named(job)
    file = named_file(job.config, job.design, job.hypothesis, job.n, job.chunk)
    isfile(file) && return 0.0
    t = @elapsed df = named_tests_job(job)
    jobinfo = Dict(string(k) => v for (k, v) in pairs(job) if k != :config)
    wsave(file, Dict("named" => df, "job" => jobinfo, "config" => job.config, "meta" => run_meta()))
    return t
end

"""
    collect_named(config) -> DataFrame

All named-test results of `config` found in `data/sims/<name>` (files `named_*.jld2`), with the
columns `design`, `hypothesis`, `n` added.
"""
function collect_named(config)
    root = datadir("sims", config.name)
    dfs = DataFrame[]

    for (dir, _, files) in walkdir(root), f in files
        (startswith(f, "named") && endswith(f, ".jld2")) || continue
        d = wload(joinpath(dir, f))
        df = copy(d["named"])
        job = d["job"]
        df.design = fill(Symbol(job["design"]), nrow(df))
        df.hypothesis = fill(Symbol(job["hypothesis"]), nrow(df))
        df.n = fill(Int(job["n"]), nrow(df))
        push!(dfs, df)
    end

    isempty(dfs) && error("no named-test results in $root")
    return sort!(reduce(vcat, dfs), [:design, :hypothesis, :n, :rep, :test])
end

"""
    named_rates(df; α=0.05) -> DataFrame

Rejection rates of the named tests per design, hypothesis, n and test (`p ≤ α`; for the
likelihood-ratio tests both the boundary mixture `rate` and the naive `rate_naive`), with the
Monte Carlo standard error, the number of replicates, the added covariate and `k`, and the shares of
singular augmented fits.
"""
function named_rates(df::DataFrame; α=0.05)
    ok = filter(r -> r.status == "ok" && !isnan(r.p), df)
    rates = combine(groupby(ok, [:design, :hypothesis, :n, :test]),
        :p => (p -> mean(p .<= α)) => :rate,
        :p_naive => (p -> all(isnan, p) ? NaN : mean(p .<= α)) => :rate_naive,
        nrow => :reps,
        :added => first => :added,
        :k => first => :k,
        :singular_base => mean => :singular_base,
        :singular_aug => mean => :singular_aug)
    rates.se = sqrt.(rates.rate .* (1 .- rates.rate) ./ rates.reps)
    rates.α .= α
    return sort!(rates, [:design, :hypothesis, :n, :test])
end
