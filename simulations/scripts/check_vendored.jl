# Regression check of the vendored GOFLMM package against the stored results of the paper:
#   1. kb07: the package's p-values must reproduce data/exp_pro/application/kb07.csv (the paper's
#      numbers) in every nondegenerate cell (the two algebraically zero level-specific processes
#      of the maximal model are skipped);
#   2. replicates 1:3 of seven scenarios of the paper configuration at n = 1000 must be bit-identical
#      to the stored results of the paper run: data/exp_pro/paper/reference_replicates.csv holds these
#      replicates of the run's chunks (the raw results themselves are not kept).
#
#   julia +1.12 --project=. -t 4 scripts/check_vendored.jl          (SKIP_KB07=1 skips part 1; ~2 min)
#
# Writes nothing. Added 2026-10-11 with the port of the revalidated package sources (see
# GOFLMM/VENDORED.md).
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, DataFrames, CSV, Statistics, Random, MixedModels
const GS = GOFLMMSimulations

# ---- 1. kb07 -------------------------------------------------------------------------------
if get(ENV, "SKIP_KB07", "0") != "1"
println("== kb07 (ML, B = 999, seed 1)")
res, _ = GS.run_application(:kb07; n_p=1000)
stored = CSV.read(datadir("exp_pro", "application", "kb07.csv"), DataFrame)
key(r) = (r.model, r.process, r.weights)
sd = Dict(key(r) => (r.KS, r.CvM) for r in eachrow(stored))
nmatch = 0; ndiff = 0; nmissing = 0; maxd = 0.0
maximal_level(r) = occursin("aximal", r.model) && r.process in ("O_subj", "O_item")
for r in eachrow(res)
    haskey(sd, key(r)) || (global nmissing += 1; continue)
    maximal_level(r) && continue          # algebraically zero processes: ranks are noise
    ks, cvm = sd[key(r)]
    d = max(abs(ks - r.KS), abs(cvm - r.CvM))
    global maxd = max(maxd, d)
    if d > 0
        global ndiff += 1
        println("  DIFF ", key(r), " stored ", (ks, cvm), " now ", (r.KS, r.CvM))
    else
        global nmatch += 1
    end
end
println("kb07: matched $nmatch cells, differing $ndiff, missing keys $nmissing, max |Δp| = $maxd")
println("distinct F ordering values per model: ",
        [(m, length(unique(GOFLMM.calculate_yF(GOFLMM.LMM(fit(MixedModel, f, GS.load_dataset(:kb07);
            contrasts=GS.EFFECTS_CODING[:kb07], progress=false)), 0)))) for (m, f) in GS.APPLICATIONS[:kb07]])

end
# ---- 2. continuous replicates ----------------------------------------------------------------
println("== paper configuration, replicates 1:3 at n = 1000")
config = CONFIGS["paper"]
ref = CSV.read(datadir("exp_pro", "paper", "reference_replicates.csv"), DataFrame)      # rows in the order of the chunks
tot = 0; bad = 0
for (design, hyp) in [(:single, :H0), (:nested, :H0), (:nested, :fixed), (:crossed, :H0), (:finite, :H0), (:three, :H0), (:three, :slope1)]
    job = (; config, design, hypothesis=hyp, n=1000, chunk=1, reps=1:3)
    df = GS.run_job(job)
    st = ref[(ref.design .== string(design)) .& (ref.hypothesis .== string(hyp)) .& (ref.n .== 1000) .& (ref.rep .<= 3), :]
    if nrow(st) != nrow(df)
        println("  $design/$hyp: row count differs ($(nrow(st)) stored vs $(nrow(df)) now)"); global bad += 1; continue
    end
    same = all(isequal.(st.p, df.p)) && all(isequal.(st.c_sel, df.c_sel)) && st.process == df.process && st.weights == df.weights
    global tot += 1
    same || (global bad += 1)
    println("  $design/$hyp: ", same ? "bit-identical" : "DIFFERENT", " (", nrow(df), " rows; max |Δp| = ",
            maximum(abs.(replace(st.p .- df.p, NaN => 0.0))), ")")
end
println("continuous replicates: $tot scenarios checked, $bad differ")
