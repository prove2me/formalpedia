-- Prove2me | Theorems.hex_ef.hex_f8.Thm_ShapleyFair_lemma_2_7
-- name    : ShapleyFair.lemma_2_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:03.842232+00:00
-- url     : https://prove2.me/theorems/eff85221-96e4-5951-a185-167e3eda4b69
-- title:
--   Lemma 2.7 (corrected: the full bundle is most valuable, as the proof uses)
-- statement:
--   First, for $n\ge1$ and valid valuations for which the full bundle is a most valuable bundle ($v_i(y)\le v_i(\mathbf1)$ for every bundle $y$) and whose group-welfare maxima are attained, every $\alpha$-SVF allocation is $\alpha n$-envy-free. Second, for every $n\ge2$ and $\alpha\ge2$, a single-item linear instance and feasible $\alpha$-SVF allocation have two distinct agents for which the envy ratio is at least $(\alpha-1)n$ and the envying agent's own value is positive.
--
--   Differences from the source:
--   - correction: Section 2 valuations are only nonnegative with v_i(0) = 0, and the upper clause has no further premise → premise v_i(y) ≤ v_i(1) for every agent i and bundle y; reason: the printed clause is false without it (DISPROOF.md: n = 2, m = 1, v_1 a continuous tent peaked at 3/4 vanishing at 0 and 1, v_2(x) = 10x; x = (1/4, 3/4) is 2-SVF but v_1(x_1) = 0 < v_1(x_2)); the proof on p. 7 uses exactly v_i(x_j) ≤ v_i(1), and the non-decreasing valuations of Section 3 (p. 8) satisfy it.
--   - reading: there exists an instance and an α-SVF allocation with α ≥ 2 and envy ratio at least (α−1)n → for every n ≥ 2 and α ≥ 2, the proof's single-item linear instance (β chosen inside) has a feasible α-SVF allocation and two distinct agents with that envy ratio; reason: p. 7 presents the construction as showing the linear dependence on n is unavoidable, i.e. for every n; envy needs two distinct agents.
--   - reading: equation (1) writes f(S, y) as a maximum; Section 2 imposes no continuity → HasGroupWelfareMaxima: the defining supremum is attained for every nonempty S and every y in [0,1]^m; reason: the printed max presupposes attainment; continuous valuations (Section 3) satisfy it.
--   - encoding: at least (α−1)n approximation to envy-freeness → v_i(x_j) ≥ (α−1)n v_i(x_i) with v_i(x_i) > 0; reason: this avoids division by zero and is equivalent on the proof's instance.
-- source:
--   arXiv:2606.16743v1, Lemma 2.7, p. 7

import Definitions.hex_06.hex_4c.Def_ShapleyFair_ConcaveModel

noncomputable section

namespace ShapleyFair

/-- Both clauses of Lemma 2.7, including the explicit linear lower-bound family. The first clause
carries the premise `v_i(y) ≤ v_i(1)` used by the source proof (p. 7); without it the printed
clause is false for Section 2 valuations (see DISPROOF.md). -/
theorem lemma_2_7 :
    (∀ {n m : ℕ}, 0 < n → ∀ I : Instance n m,
      I.Valid →
      HasGroupWelfareMaxima I →
      (∀ i y, InCube y → I.value i y ≤ I.value i (fullBundle m)) →
      ∀ (α : ℝ) (x : Allocation n m), IsAllocation x → IsSVF I α x →
        IsEnvyFree I (α * n) x) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ α : ℝ, 2 ≤ α →
      ∃ β : ℝ, 1 ≤ β ∧
        let I := envyHardInstance n β
        ∃ x : Allocation n 1, ∃ i j : Fin n,
          Feasible x ∧ IsSVF I α x ∧ i ≠ j ∧
          0 < I.value i (x i) ∧
          (α - 1) * n * I.value i (x i) ≤ I.value i (x j)) := by sorry

end ShapleyFair
