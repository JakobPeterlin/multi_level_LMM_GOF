#!/usr/bin/env python3
"""Classify the hypotheses listed by tools/inventory.py (audit/hypotheses.tsv) into the classes of
the hypothesis audit and write audit/hypotheses_classified.tsv and the counts.

(a) a cited classical theorem stated as a hypothesis;
(b) an assumed property of the data, model or algorithm that the manuscript also assumes
    (a printed condition of the statement, or of the lemma itself);
(c) an assumed step that the manuscript proves in writing or takes from another statement; the
    note says which formal theorem discharges it (or that it stays written);
(d) a definitional or regularity input (instance arguments, measurability, parameter ranges,
    definitions of auxiliary objects).

Rules: instance arguments, measurability statements and parameter ranges are (d); the (c) cases are
listed by hand in C below; everything else is (b).  No hypothesis is of class (a): no cited theorem
is a hypothesis of a cited formal theorem (checked by reading every type in the inventory; the
Prop-valued definitions of the bundle are conditions, not cited results)."""
import collections, csv, re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
rows = list(csv.reader(open(root / 'audit' / 'hypotheses.tsv'), delimiter='\t'))[1:]

# (theorem suffix, hypothesis name or position among anonymous hypotheses) -> note
ORACLE = 'discharged by the oracle theorem: its conclusion is a tight measurable limit (LMMGlobalOracle.*, SmoothGlobalOracle.*), identified with the limit of (E2)/(S3) by LimitIdentification'
STAT = 'conclusion of the process-limit theorems (thm:estimated, thm:secondary) composed with the statistic; discharged by PValues.ks_primary_law / ks_conditional and the CvM limit theorems'
C = {
    ('EstimatedProcesses.estimated_of_oracle_limit', 'htY'): ORACLE,
    ('EstimatedProcesses.estimated_of_oracle_limit', 'hWY'): ORACLE,
    ('EstimatedProcesses.estimated_of_oracle_limit', 'htG'): ORACLE,
    ('SecondaryTransfer.conditional_secondary_limit', '*'): 'abstract transfer step; its hypotheses are derived from (S0)-(S4), (O3) and Lemma lem:anchored-supremum by SecondaryIndicator.* / SecondarySmooth.*',
    ('PValues.pvalue_uniform', 'hT'): STAT,
    ('PValues.pvalue_uniform', 'hp'): 'p-value expansion p_n = 1 - Phi(T) + o_p(1); discharged by PValues.pvalue_expansion_in_probability',
    ('MonteCarlo.mc_rejection_limit', 'hT'): STAT,
    ('MonteCarlo.mc_rejection_limit', 'hp'): 'conditional exceedance probability = 1 - Phi(T) + o_p(1); discharged by PValues.pvalue_expansion_in_probability',
    ('MonteCarlo.mc_pvalue_limit', 'hT'): STAT,
    ('MonteCarlo.mc_pvalue_limit', 'hpm'): 'p-value expansion; discharged by PValues.pvalue_expansion_in_probability',
    ('PValues.ks_primary', 'hconv'): 'conclusion of thm:estimated (EstimatedProcesses.*)',
    ('PValues.ks_primary_law', 'hconv'): 'conclusion of thm:estimated (EstimatedProcesses.*)',
    ('MeasureCramerVonMises.cvm_primary', 'hconv'): 'conclusion of thm:estimated',
    ('MeasureCramerVonMises.cvm_primary', 'htY'): ORACLE,
    ('MeasureCramerVonMises.cvm_primary', 'hYU'): 'uniformly continuous limit paths: conclusion of the oracle theorem under (O3) (LimitIdentification)',
    ('MeasureCramerVonMises.cvm_conditional', 'htG'): ORACLE,
    ('MeasureCramerVonMises.cvm_conditional', 'hGU'): 'uniformly continuous limit paths: conclusion of the oracle theorem under (O3)',
    ('CDFCvMLimits.*', 'hconv'): 'conclusion of thm:estimated',
    ('CDFCvMLimits.*', 'htY'): ORACLE,
    ('CDFCvMLimits.*', 'hYU'): 'uniformly continuous limit paths: conclusion of the oracle theorem under (O3) with the printed choice of rho_0',
    ('ImplementedCvM.*', 'hconv'): 'conclusion of thm:estimated / thm:secondary (process limit in the raw-cdf geometry)',
    ('ImplementedCvM.*', 'hcond'): 'conclusion of thm:secondary',
    ('SampledKolmogorovSmirnov.sampled_primary_limit', 'hconv'): 'conclusion of thm:estimated restricted to S (precompose)',
    ('SampledKolmogorovSmirnov.sampled_pvalue_uniform', 'hprimary'): 'conclusion of thm:estimated restricted to S',
    ('SampledKolmogorovSmirnov.sampled_pvalue_uniform', 'hsecondary'): 'conclusion of thm:secondary restricted to S',
    ('JointScaleCorollary.*', 'hprimproc'): 'joint process limit over the J columns; derived from the per-column limits and the joint (O2), (E2) by JointScalePrimary (written step (a) of the proof of prop:minp-scales)',
    ('JointScaleCorollary.*', 'hsecproc'): 'joint conditional limit over the J columns; derived from the per-column limits and the joint (S3) by JointScaleSecondary',
    ('JointScaleCorollary.*', 'hΦ'): 'the statistics are 1-Lipschitz in the supremum norm (proof of prop:minp-scales); immediate for the KS statistic (norm) and the grid maximum',
    ('WeakRankCalibration.minp_fixed', 'hprim'): 'joint limit of the statistic vectors: part (a) of prop:minp-scales, from JointScaleCorollary',
    ('Consistency.pvalue_tendsto_zero', 'hprim'): 'divergence of the primary statistic: Consistency.primary_statistic_diverges',
    ('FittedGridConsistency.grid_pvalue_tendsto_zero', 'hprim'): 'divergence of the grid statistic: FittedGridConsistency.primary_grid_statistic_diverges',
    ('Consistency.consistency_of_secondary', 'hsup'): 'conditional supremum tail of the leading secondary process: AnchoredSupremum.leading_*_sup_tail (lem:anchored-supremum)',
    ('Consistency.secondary_statistic_tight', 'hsup'): 'conditional supremum tail: AnchoredSupremum.leading_*_sup_tail',
    ('FittedGridConsistency.grid_consistency_of_secondary', 'hsup'): 'conditional supremum tail: AnchoredSupremum.leading_*_sup_tail',
    ('Consistency.consistency_of_secondary', 'hid'): 'exact secondary identity (definition of the secondary process); SecondaryProcesses.marks_identity',
    ('FittedGridConsistency.grid_consistency_of_secondary', 'hid'): 'exact secondary identity; SecondaryProcesses.marks_identity',
    ('P0.FPerturbation.oracle_perturbation', 'hjoint'): 'conditional i.i.d. oracle rows: discharged by P0.FKnown.F_known (in P0.FPerturbation.F_perturbation)',
    ('P0.FPerturbation.oracle_perturbation', 'hband'): 'conditional anti-concentration of the oracle secondary statistics: discharged by GaussianContractionContinuity.random_secondary_continuity under (PN) (lem:projected-anticoncentration)',
    ('P0.FPerturbation.oracle_perturbation', 'hatom'): 'atomless oracle secondary statistics: discharged by GaussianContractionContinuity.random_secondary_continuity under (PN)',
    ('P0.FPerturbation.perturbation_agree', 'hΔ'): 'row errors: derived from Delta_0, Delta_1 in P0.FPerturbation.oracle_perturbation',
    ('P0.FPerturbation.perturbation_agree', 'hanti'): 'pairwise anti-concentration of oracle rows: derived in P0.FPerturbation.oracle_perturbation (pair_band)',
}
# the anonymous hypotheses of the estimated and secondary theorems that are (c):
ANON_C = {
    'SecondaryIndicator.': {3: ORACLE},   # tightness of Glim under the joint law
    'SecondarySmooth.': {3: ORACLE},
    'P0.NormalisedSecondary.secondary_': {3: ORACLE},   # the same theorems with the normalisation M_n
}
# definitional inputs of the 17 November 2026 additions (class (d))
D_SPECIAL = {
    ('P0.NormalisedSecondary.*', 'hMi'): 'definition of the normalisation: M_n invertible (Mi * Mn = 1)',
    ('P0.FKnown.F_known', 'hWV'): 'definition of the whitener: Wh = V^{-1/2}, Vr = V^{1/2}, Wh Vr = I',
    ('P0.FPerturbation.F_perturbation', 'hWV'): 'definition of the whitener: Wh = V^{-1/2}, Vr = V^{1/2}, Wh Vr = I',
    ('P0.TildeBL.*', 'hb'): 'definition of the bounded-Lipschitz test functions: |h| <= 1',
    ('P0.TildeBL.*', 'hL'): 'definition of the bounded-Lipschitz test functions: h 1-Lipschitz',
}
TIGHT_GL = ('EstimatedProcesses.estimated_', 'EstimatedSmooth.estimated_')


def classify(th, h, k, ty, anon_index):
    t = re.sub(r'^(∀[^,]*, )+', '', ty)
    short = th.replace('ResidualProcesses.', '')
    for (pat, name), note in C.items():
        if (short == pat or (pat.endswith('*') and short.startswith(pat[:-1]))) and name in (h, '*') \
                and k != 'inst':
            if name == '*' and (re.match(r'(AE)?Measurable', t) or k == 'inst'):
                break
            return 'c', note
    for (pat, name), note in D_SPECIAL.items():
        if (short == pat or (pat.endswith('*') and short.startswith(pat[:-1]))) and name == h:
            return 'd', note
    if h == 'htGl' and short.startswith(TIGHT_GL):
        return 'c', ORACLE
    for pre, idx in ANON_C.items():
        if short.startswith(pre) and h.startswith('a._') and anon_index in idx:
            return 'c', idx[anon_index]
    if k == 'inst':
        return 'd', 'instance argument'
    if re.match(r'(AE)?Measurable|MeasurableSet|.*StronglyMeasurable', t):
        return 'd', 'measurability (measurability conventions of the setting)'
    simple = '→' not in t and '∀' not in t and '∃' not in t
    if simple and (re.match(r'(0|1) (<|≤) ', t) or re.search(r' ≠ 0$', t) or 'Set.Ioo' in t) or \
            simple and (re.search(r'≤ Fintype.card', t) or re.match(r'[A-Za-zα-ωΑ-Ω₀-₉]+ (<|≤) [0-9]', t)):
        return 'd', 'parameter range'
    return 'b', ''


out, counts, per = [], collections.Counter(), collections.defaultdict(collections.Counter)
anon = collections.Counter()
for th, h, k, ty in rows:
    i = anon[th]
    if h.startswith('a._'):
        anon[th] += 1
    c, note = classify(th, h, k, ty, i)
    counts[c] += 1
    per[th][c] += 1
    out.append((th, h if not h.startswith('a._') else f'(anonymous {i + 1})', k, c, note, ty))
with open(root / 'audit' / 'hypotheses_classified.tsv', 'w', newline='') as f:
    w = csv.writer(f, delimiter='\t', lineterminator='\n')
    w.writerow(['theorem', 'hypothesis', 'binder', 'class', 'note', 'type'])
    w.writerows(out)
print(f'{len(per)} theorems, {len(out)} hypotheses: ' +
      ', '.join(f'({c}) {counts[c]}' for c in 'abcd'))
