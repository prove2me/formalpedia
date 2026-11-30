-- Prove2me | solution 1 for SheafCohomologyRobustness.holonomy_forces_certificate_gap
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-13T03:10:45.377444+00:00
-- url     : https://prove2.me/submissions/5e2e7bf8-1359-4a1e-8d27-5439aa73298b

-- Sol generated from MachineLearning/SheafCohomologyRobustness/CyclicHolonomy.lean
import Mathlib
import Definitions.hex_fe.hex_8e.Def_MachineLearning_SheafCohomologyRobustness_Cohomology
import Definitions.hex_65.hex_72.Def_MachineLearning_SheafCohomologyRobustness_CyclicHolonomy
import Theorems.hex_f3.hex_d6.Thm_SheafCohomologyRobustness_cyclic_defect_attained
import Theorems.hex_99.hex_38.Thm_SheafCohomologyRobustness_deltaCyc_sum_zero
/-
Copyright (c) 2025 Harmonic. All rights reserved.
Released under Apache 2.0 license.

# Exact Computation of `H¹` of the Loop Nerve, and the Quantitative Defect Theorem

`SheafCohomologyRobustness.Cohomology` proved that the cyclic (loop) nerve has
*nonvanishing* first cohomology, by exhibiting one non-coboundary.  This file
computes the cohomology **exactly** and extracts the resulting quantitative
certified-robustness statement.

Main results.

* `deltaCyc_of_sum_zero` / `isCoboundary_iff_holonomy_zero` — a cyclic overlap
  discrepancy `g` glues **iff** its holonomy `∑ᵢ gᵢ` vanishes.  Together with
  `Cohomology.deltaCyc_sum_zero` this identifies the coboundaries with the
  hyperplane `{∑ g = 0}`.
* `range_deltaCycL_eq_ker_holonomy` — the same statement as an equality of
  submodules, `range δ_cyc = ker(holonomy)`.
* `cyclicH1EquivReal`, `finrank_cyclicH1` — hence
  `H¹(loop nerve, ℝ) ≃ₗ[ℝ] ℝ` and `dim H¹ = 1`: the holonomy is a *complete*
  invariant of the cohomology class, so the loop nerve carries exactly one
  independent adversarial obstruction.
* `cyclic_defect_lower_bound` / `cyclic_defect_attained` /
  `cyclic_defect_isLeast` — the **quantitative defect theorem**: the best
  uniform approximation of `g` by a coboundary has error exactly
  `|∑ᵢ gᵢ| / (n+1)`.  Cohomology is thereby given a metric meaning: the size of
  the obstruction class is the unavoidable certificate mismatch.
* `holonomy_forces_certificate_gap` — consequently, a loop of `n+1` regions with
  holonomy `H` admits **no** global certificate assignment whose per-overlap
  mismatch is smaller than `|H| / (n+1)`: an explicit adversarial witness scale.

-- !-- Lab Notes -- !--
* Hypothesis (Hypothesizer): "`H¹` of a loop is one-dimensional, and its class
  has a *metric* meaning: the norm of the class equals the smallest achievable
  uniform certificate mismatch, `|holonomy|/(number of regions)`."
* Experiment (Experimenter): the potential `f k = ∑_{j < k} g j` works verbatim
  for the cyclic nerve *provided* the loop sum vanishes; the wrap-around index
  `n ↦ 0` is the only case needing the hypothesis, and it is exactly where the
  holonomy is consumed (`deltaCyc_of_sum_zero`, second branch).
* Analysis (Analyst): the lower bound `|∑ g| ≤ (n+1) ε` is a pure averaging /
  triangle-inequality argument, and it is *tight* because the constant cochain
  `(∑ g)/(n+1)` realises it — the extremal cochain is the harmonic (constant)
  representative of the class.  This is the discrete Hodge-theoretic statement:
  each class has a unique constant representative of minimal sup-norm.
* Critique (Critic): the defect statement is stated as `IsLeast`, so it is not
  an unattained infimum; both bounds are proved, and the `n = 0` corner case
  (single region, self-loop) is covered since `(n : ℝ) + 1 > 0` always.
* Synthesis (PI): with `GraphNervePoincare.discrete_poincare_lemma` (qualitative,
  arbitrary nerve) plus this file (quantitative, loop nerve) the cohomological
  robustness ledger is complete for `1`-dimensional nerves.
-/


open BigOperators Finset

open SheafCohomologyRobustness

variable {n : ℕ}

/-! ## §1. An explicit primitive for zero-holonomy cyclic cochains -/






/-! ## §2. `H¹` of the loop nerve is one-dimensional -/








/-! ## §3. The quantitative defect theorem -/

/-- **Lower bound.**  No potential can approximate `g` uniformly better than
`|holonomy| / (n+1)`: if every overlap mismatch is at most `ε`, then
`|∑ᵢ gᵢ| ≤ (n+1) ε`. -/
theorem cyclic_defect_lower_bound (g f : Fin (n + 1) → ℝ) (ε : ℝ)
    (h : ∀ i, |deltaCyc f i - g i| ≤ ε) :
    |∑ i, g i| ≤ ((n : ℝ) + 1) * ε := by
  have hsum : ∑ i, (deltaCyc f i - g i) = - ∑ i, g i := by
    rw [Finset.sum_sub_distrib, deltaCyc_sum_zero f]
    ring
  have habs : |∑ i, (deltaCyc f i - g i)| ≤ ∑ _i : Fin (n + 1), ε :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)
  rw [hsum, abs_neg] at habs
  simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using habs


/-- **Defect theorem.**  The least uniform certificate mismatch achievable by any
global potential on a loop of `n+1` regions equals `|holonomy| / (n+1)`.  The
cohomology class of `g` thus has an exact metric size. -/
theorem cyclic_defect_isLeast (g : Fin (n + 1) → ℝ) :
    IsLeast {ε : ℝ | ∃ f, ∀ i, |deltaCyc f i - g i| ≤ ε}
      (|∑ j, g j| / ((n : ℝ) + 1)) := by
  constructor
  · obtain ⟨f, hf⟩ := cyclic_defect_attained g
    exact ⟨f, fun i => le_of_eq (hf i)⟩
  · rintro ε ⟨f, hf⟩
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have := cyclic_defect_lower_bound g f ε hf
    rw [div_le_iff₀ hpos]
    linarith



open SheafCohomologyRobustness in
theorem solution(g : Fin (n + 1) → ℝ) (f : Fin (n + 1) → ℝ)
    (hH : ∑ i, g i ≠ 0) :
    ∃ i, |∑ j, g j| / ((n : ℝ) + 1) ≤ |deltaCyc f i - g i| := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨i₀⟩ : Nonempty (Fin (n + 1)) := ⟨0⟩
  classical
  set ε := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ (fun i => |deltaCyc f i - g i|) with hε
  have hle : ∀ i, |deltaCyc f i - g i| ≤ ε := fun i =>
    Finset.le_sup' (fun i => |deltaCyc f i - g i|) (Finset.mem_univ i)
  have hlb := (cyclic_defect_isLeast g).2 ⟨f, hle⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨i₀, Finset.mem_univ i₀⟩
    (fun i => |deltaCyc f i - g i|)
  have : ε < |∑ j, g j| / ((n : ℝ) + 1) := by rw [hε, hi]; exact hcon i
  have hpos : 0 < |∑ j, g j| := abs_pos.mpr hH
  linarith
