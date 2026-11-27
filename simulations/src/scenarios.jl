## Designs (random-effect structures) and hypotheses (fitted models) of the simulation study.
#
# Every design uses the fixed design X = [1, x₁, x₂, x₁²] with x₁, x₂ ~ U(0, 1) and
# β = (β₀, β₁, β₂, β_q). Under H0 β_q = 0 and the fitted model is the data-generating one
# without the x₁² column. The random slopes are always present in the data (with standard
# deviations s₁, s₂), so that H0 and the random-part alternatives are fitted to the SAME data
# sets (the replicate seed depends on design, n and replicate only), which makes the
# comparisons between hypotheses paired.
#
#   design    levels (l = 1, 2, …)                       groups (n observations)
#   :single   subject [1, x₁]                            n/10 (size 10)
#   :nested   subject [1, x₁] ⊂ cluster [1, x₂]          n/5 (size 5), n/50 (10 subjects)
#   :crossed  subject [1, x₁] × item [1, x₂]             √n × √n, every pair once
#   :finite   subject [1, x₁] ⊂ centre [1]               n/10, 5 centres (fixed)
#   :three    subject [1, x₁] ⊂ cluster [1, x₂] × item [1]   n/10, n/50, √n (random pairs)
#
#   hypothesis     data                   fitted model
#   :H0            β_q = 0                correct
#   :fixed         β_q ≠ 0                x₁² omitted                       (fixed part)
#   :slope1        as H0                  random slope of level 1 omitted   (one level)
#   :slope2        as H0                  random slope of level 2 omitted   (one level)
#   :slopes        as H0                  both random slopes omitted        (several levels)
#   :fixed_slope1  β_q ≠ 0                x₁² and slope of level 1 omitted  (fixed & random)
#   :omit2, :omit3 as H0                  level 2 (3) omitted entirely      (missing level)

const DESIGNS = [:single, :nested, :crossed, :finite, :three]

"Fixed integer ids of the designs; they enter the replicate seeds and must never change."
const DESIGN_ID = Dict(:single => 1, :nested => 2, :crossed => 3, :finite => 4, :three => 5,
    :crossfix => 9)    # paper 0 (16 Nov 2026): crossed design with a fixed number (10) of items

# Paper 0 addition (not part of DESIGNS, so the configurations of the ancestor study are unchanged):
#   :crossfix  subject [1, x₁] × item [1, x₂]   n/10 subjects of 10, 10 items (fixed), every pair once
const EXTRA_DESIGNS = [:crossfix]

const HYPOTHESES = Dict(
    :single => [:H0, :fixed, :slope1, :fixed_slope1],
    :nested => [:H0, :fixed, :slope1, :slope2, :slopes, :fixed_slope1, :omit2],
    :crossed => [:H0, :fixed, :slope1, :slope2, :slopes, :fixed_slope1, :omit2],
    :finite => [:H0, :fixed, :slope1, :omit2],
    :three => [:H0, :fixed, :slope1, :slope2, :slopes, :omit3],
    :crossfix => [:H0, :fixed, :slope1, :slope2],
)

const LEVEL_NAMES = Dict(
    :single => [:subject],
    :nested => [:subject, :cluster],
    :crossed => [:subject, :item],
    :finite => [:subject, :centre],
    :three => [:subject, :cluster, :item],
    :crossfix => [:subject, :item],
)

"Short descriptions used in figure titles and tables."
const HYPOTHESIS_LABELS = Dict(
    :H0 => "H₀",
    :fixed => "omitted x₁²",
    :slope1 => "omitted slope, level 1",
    :slope2 => "omitted slope, level 2",
    :slopes => "omitted slopes, levels 1 and 2",
    :fixed_slope1 => "omitted x₁² and slope, level 1",
    :omit2 => "omitted level 2",
    :omit3 => "omitted level 3",
)

const DESIGN_LABELS = Dict(
    :single => "one level",
    :nested => "two nested levels",
    :crossed => "two crossed levels",
    :finite => "nested, 5 centres",
    :three => "three levels (nested × crossed)",
    :crossfix => "crossed, 10 items",
)

"""
Default effect sizes. Under H0 the random slopes have the standard deviations `s1`, `s2` of
the random-part alternatives; `βq` is the coefficient of x₁² under the fixed alternatives.
"""
const DEFAULT_EFFECTS = (σ=1.0, β=[1.0, 1.0, 1.0], βq=1.0, d1=1.0, s1=0.75, d2=1.0, s2=0.75, d3=0.7)

"""
Paper 0, O_∅ pilot (17 Nov 2026): an extra fixed-part alternative, not in `HYPOTHESES` (so no existing configuration
changes): `:x1x2`, the data contain the interaction x₁x₂ with coefficient `βint` (default 1.0; its residual variance
after [1, x₁, x₂] is 1/144, that of x₁² 1/180), the fitted model is that of H0. The fixed design then has a fifth
column, so the data sets differ from those of the other hypotheses with the same replicate seed.
"""
const EXTRA_HYPOTHESES = Dict(d => [:x1x2] for d in [:single, :nested, :crossed, :finite, :three, :crossfix])


"""
    level_groups(design, n)

Numbers of groups of the levels of `design` for `n` observations.
"""
function level_groups(design::Symbol, n::Integer)
    if design == :single
        return [n ÷ 10]
    elseif design == :nested
        return [n ÷ 5, n ÷ 50]
    elseif design == :crossed
        m1 = round(Int, sqrt(n))
        return [m1, round(Int, n / m1)]
    elseif design == :finite
        return [n ÷ 10, 5]
    elseif design == :three
        return [n ÷ 10, n ÷ 50, round(Int, sqrt(n))]
    elseif design == :crossfix
        return [n ÷ 10, 10]
    end
    throw(ArgumentError("unknown design :$design"))
end


"""
    build_scenario(design, hypothesis, n, effects=DEFAULT_EFFECTS)

The data-generating design and fitted model of one scenario: a named tuple with the levels
(`Vector{LevelDesign}`), `β` (length 4, on `[1, x₁, x₂, x₁²]`), `σ`, the number `mfit` of
fitted fixed-effect columns and the level names.
"""
function build_scenario(design::Symbol, hypothesis::Symbol, n::Integer, effects=DEFAULT_EFFECTS)
    hypothesis in HYPOTHESES[design] || hypothesis in get(EXTRA_HYPOTHESES, design, Symbol[]) ||
        throw(ArgumentError("hypothesis :$hypothesis is not defined for :$design"))
    e = effects
    m = level_groups(design, n)
    all(>=(2), m) || throw(ArgumentError("n = $n gives fewer than two groups at some level of :$design"))

    fixed_alt = hypothesis in (:fixed, :fixed_slope1)
    β = hypothesis == :x1x2 ? [e.β; 0.0; get(e, :βint, 1.0)] : [e.β; fixed_alt ? e.βq : 0.0]
    kfit1 = hypothesis in (:slope1, :slopes, :fixed_slope1) ? 1 : 2
    kfit2 = hypothesis in (:slope2, :slopes) ? 1 : 2
    D(d, s) = [d 0.0; 0.0 s]

    subject(nm) = LevelDesign(:subject, nm, :blocks, [1, 2], D(e.d1, e.s1); kfit=kfit1)

    levels = if design == :single
        [subject(m[1])]
    elseif design == :nested
        [subject(m[1]),
            LevelDesign(:cluster, m[2], :nested, [1, 3], D(e.d2, e.s2); kfit=kfit2, parent=1, omit=hypothesis == :omit2)]
    elseif design == :crossed
        [subject(m[1]),
            LevelDesign(:item, m[2], :cyclic, [1, 3], D(e.d2, e.s2); kfit=kfit2, omit=hypothesis == :omit2)]
    elseif design == :crossfix
        [subject(m[1]),
            LevelDesign(:item, m[2], :cyclic, [1, 3], D(e.d2, e.s2); kfit=kfit2, omit=hypothesis == :omit2)]
    elseif design == :finite
        [subject(m[1]),
            LevelDesign(:centre, m[2], :nested, [1], fill(e.d2, 1, 1); parent=1, omit=hypothesis == :omit2)]
    elseif design == :three
        [subject(m[1]),
            LevelDesign(:cluster, m[2], :nested, [1, 3], D(e.d2, e.s2); kfit=kfit2, parent=1),
            LevelDesign(:item, m[3], :shuffled, [1], fill(e.d3, 1, 1); omit=hypothesis == :omit3)]
    end

    return (; design, hypothesis, n, levels, β, σ=e.σ, mfit=3, names=LEVEL_NAMES[design])
end


"""
    process_labels(fm)

Labels of the columns of `gof(...).p_vals` for the fitted model `fm`: `"F"`, `"O"` and
`"O_l"` with `l` the level of the DESIGN (MixedModels orders the random-effect terms by their
number of random effects, so the package's `O_1, O_2, …` need not be the design's levels).
"""
function process_labels(fm::LinearMixedModel)
    ls = [parse(Int, chop(string(rt.trm.sym); head=1, tail=0)) for rt in fm.reterms]
    return ["F"; "O"; ["O_$l" for l in ls]]
end
