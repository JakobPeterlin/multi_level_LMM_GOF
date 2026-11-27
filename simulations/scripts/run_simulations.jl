# Run a simulation configuration (default: the smoke test).
#
#   julia +1.12 --project=. scripts/run_simulations.jl [config] [key=value ...]
#
# e.g. `scripts/run_simulations.jl paper`, `scripts/run_simulations.jl paper workers=6`, or a part
# of the grid, `scripts/run_simulations.jl paper ns=32000 workers=4 threads=4`.
# Results go to data/sims/<config>; finished chunks are skipped, so an interrupted run is
# resumed by starting it again. Overrides replace fields of the configuration: integers, and
# `ns` as a comma-separated list, `designs` as a comma-separated list of design names, `name` as a string.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations

name = isempty(ARGS) ? "smoke" : ARGS[1]
parse_override(k, v) = k == "ns" ? parse.(Int, split(v, ',')) :
    k == "designs" ? Symbol.(split(v, ',')) :                 # a subset of the designs, e.g. designs=single,nested
    k == "name" ? String(v) : parse(Int, v)
overrides = Dict(Symbol(k) => parse_override(k, v) for (k, v) in split.(ARGS[2:end], '='))
config = get_config(name; overrides...)
println("configuration ", name, ": ", length(scenarios(config)), " scenarios × ", length(config.ns), " sizes × ",
    config.reps, " replicates, B = ", config.n_p - 1)
run_config(config)
