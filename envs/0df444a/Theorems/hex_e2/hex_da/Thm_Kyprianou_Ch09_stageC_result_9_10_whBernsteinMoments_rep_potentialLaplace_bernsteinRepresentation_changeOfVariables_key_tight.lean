-- Prove2me | Theorems.hex_e2.hex_da.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_tight
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_tight
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T20:36:13.236347+00:00
-- url     : https://prove2.me/theorems/e2da81fa-4665-5904-a889-db76003bc2b0
-- title:
--   KEY chain leaf KEY-TIGHT (corrected, repair R1): tightness and cluster-point extraction for finite measures on [0,infty) from uniform mass and lintegral first-moment bounds
-- statement:
--   Leaf KEY-TIGHT of the KEY (Post-Widder) chain inside B3' (changeOfVariables), Track A Bernstein extension build, in CORRECTED form under repair R1 (2026-12-06). This node supersedes the KEY-TIGHT statement printed in the build's decomposition document, whose third hypothesis was a BOCHNER first-moment bound: in Mathlib the Bochner integral of a non-integrable function is 0 by definition (integral_undef), so that hypothesis is satisfied vacuously by infinite-first-moment sequences — and the printed statement is FALSE in substance: for the probability measure mu with density proportional to 1/(t^2 ln t) on [2, infinity) (finite mass, first moment +infinity), every shift sigma_m = mu.map (. + m) satisfies the printed support, mass and "first-moment" hypotheses, yet its mass escapes to infinity and it has no cluster point in FiniteMeasure R (the constant test function 1 excludes the zero measure; a compactly supported test function excludes every nonzero candidate). The falsified print was never published (falsify-first caught it pre-publication). Repair R1, adopted here: the first-moment hypothesis is stated in LINTEGRAL form, integral^- t in Ici 0, ENNReal.ofReal t d(sigma m) <= 1, which is a genuine moment bound for every sequence (the countermodel has lintegral = +infinity and is excluded); and the conclusion's cluster-point clause is written as MapClusterPt, the standard sequence form (the printed ClusterPt tau atTop sigma does not elaborate, ClusterPt taking a filter rather than a sequence as its second argument). Compatibility was checked clause by clause: the KEY assembly only ever applies this leaf to the finitely supported Post-Widder approximants sigma'_{x,m}, where Bochner and lintegral first moments coincide (ofReal_integral_eq_lintegral_ofReal), so every downstream discharge is unchanged and no other statement in the chain is amended. The leaf itself is the tightness/extraction step of the Post-Widder route: uniform mass bound plus uniform first-moment bound give tightness on Ici 0 by Markov's inequality (mass above level n+1 is at most ((n+1) * first moment)), and the Prokhorov compactness theorem for finite measures (mass-bounded sets with uniformly small mass outside an increasing sequence of compact sets are compact) yields a cluster point, which inherits the support condition since Iio 0 is contained in the complement of every Icc 0 (n+1) and the bounds tend to zero. Falsify-first: in the three deciding models (f = 1, f = 1/(1+theta), f = exp(-theta)) the approximant sequences are finitely supported with uniformly bounded first moments (sup over m <= 6 at x = 1: 0, 0.228, 0.360) and satisfy the Markov tail bound at every tested level; the repaired hypothesis excludes exactly the falsifying family.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); Track A Bernstein extension build (B2 + B3') for N2''' (bernsteinRepresentation), KEY/Post-Widder chain leaf KEY-TIGHT, corrected under repair R1, 2026-12-06.

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_tight :
  ∀ (σ : ℕ → FiniteMeasure ℝ),
    (∀ m : ℕ, (σ m : Measure ℝ) (Set.Iio 0) = 0) →
    (∀ m : ℕ, (σ m : Measure ℝ) Set.univ ≤ 1) →
    (∀ m : ℕ, ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal t ∂(σ m : Measure ℝ) ≤ 1) →
    ∃ τ : FiniteMeasure ℝ, (τ : Measure ℝ) (Set.Iio 0) = 0 ∧
      MapClusterPt τ atTop σ := by
  sorry

end Kyprianou.Ch09
