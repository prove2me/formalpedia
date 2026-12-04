-- Prove2me | Theorems.hex_f7.hex_df.Thm_FiniteEnergyPlane_eLpNorm_restrict_le_card_mul_of_subset_biUnion_inter
-- name    : FiniteEnergyPlane.eLpNorm_restrict_le_card_mul_of_subset_biUnion_inter
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T11:51:11.444381+00:00
-- url     : https://prove2.me/theorems/f7dffa11-e17e-50b5-a0b1-6888a1491843
-- title:
--   L^q bound on a subset of H in C from bounds on finitely many balls intersected with H
-- statement:
--   Let $F$ be a normed group, $1\le q\le\infty$, $f:\mathbb C\to F$ a.e. strongly measurable, and $H,S\subseteq\mathbb C$ measurable with $S\subseteq H$. Let $t\subseteq\mathbb C$ be finite and $s\in\mathbb R$ with $S\subseteq\bigcup_{x\in t}B(x,s)$, and let $C\in[0,\infty]$ satisfy $\|f\|_{L^q(B(x,s)\cap H)}\le C$ for every $x\in t$. Then
--   $$\|f\|_{L^q(S)}\le \#t\cdot C .$$
--
--   Role: turns uniform local bounds on half-balls $B(x,s)\cap H$ (for example in the upper half-plane $H$) into a bound on a boundary strip covered by finitely many such half-balls.
--
--   **Formalization Note** Lebesgue measure on $\mathbb C$ is `volume`; the seminorm is `eLpNorm f q (volume.restrict S)` and the bound reads `t.card * C` in `ℝ≥0∞`.
-- source:
--   Standard

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Finite-cover bound for the restricted `L^q` seminorm on a subset of `H ⊆ ℂ`, `1 ≤ q`. If
`S ⊆ H` (measurable) is covered by the balls `B(x, s)`, `x ∈ t` (a finite set), and
`‖f‖_{L^q(B(x,s) ∩ H)} ≤ C` for every `x ∈ t`, then `‖f‖_{L^q(S)} ≤ #t · C`. -/
theorem eLpNorm_restrict_le_card_mul_of_subset_biUnion_inter {F : Type*}
    [NormedAddCommGroup F] {f : ℂ → F} (hf : AEStronglyMeasurable f volume) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (H S : Set ℂ) (hH : MeasurableSet H) (hS : MeasurableSet S) (hSH : S ⊆ H)
    (t : Finset ℂ) (s : ℝ) (hcov : S ⊆ ⋃ x ∈ t, ball x s) (C : ℝ≥0∞)
    (h : ∀ x ∈ t, eLpNorm f q (volume.restrict (ball x s ∩ H)) ≤ C) :
    eLpNorm f q (volume.restrict S) ≤ t.card * C := by
  sorry

end FiniteEnergyPlane
