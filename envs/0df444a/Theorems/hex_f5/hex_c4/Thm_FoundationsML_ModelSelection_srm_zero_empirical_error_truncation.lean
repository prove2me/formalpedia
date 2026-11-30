-- Prove2me | Theorems.hex_f5.hex_c4.Thm_FoundationsML_ModelSelection_srm_zero_empirical_error_truncation
-- name    : FoundationsML.ModelSelection.srm_zero_empirical_error_truncation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:22:03.720905+00:00
-- url     : https://prove2.me/theorems/f5c4722f-b4bf-4615-8c65-ce3af081e416
-- title:
--   Zero empirical error at $k_0$ makes SRM indices $k>k_0$ unnecessary
-- statement:
--   Zero empirical error truncates the SRM search (remark after Theorem 4.2).
--
--   Let $(H_k)_{k\ge1}$ be a nested family of sets of $\{-1,+1\}$-valued hypotheses on a measurable space $X$ with a probability distribution $D$, such that the empirical Rademacher complexity of each $H_k$ is a measurable function of the sample. For a sample $S$ of size $m$ consider the SRM objective
--   $$F_k(h)=\widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\frac{\log k}{m}}\qquad(h\in H_k).$$
--   If some $h_0\in H_{k_0}$ has zero empirical error, $\widehat R_S(h_0)=0$, then
--   $$F_{k_0}(h_0)\le F_k(h)\qquad\text{for every }k\ge k_0\text{ and every }h\in H_k.$$
--   In particular $\min_{h\in H_{k_0}}F_{k_0}(h)\le\min_{h\in H_k}F_k(h)$ for all $k>k_0$, so only the finitely many indices $k\le k_0$ need to be considered in SRM.
--
--   The penalty $\mathfrak R_m(H_k)+\sqrt{\log k/m}$ is non-decreasing in $k$ for nested families, and once a class fits the sample perfectly, enlarging it cannot reduce the empirical term further.
--
--   **Formalization Note.** The measurability of the empirical Rademacher complexities is used for the monotonicity $\mathfrak R_m(H_{k_0})\le\mathfrak R_m(H_k)$ (Bochner integrals).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, remark after Theorem 4.2 ('if for some k0, the empirical error of the ERM solution for H_k0 is zero, ... only finitely many indices need to be considered in SRM'), pp. 67-68

import Mathlib
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Remark after Theorem 4.2 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, p. 67): if some `h₀ ∈ H_{k₀}` has zero empirical error on `S`, then
`F_{k₀}(h₀) ≤ F_k(h)` for every `k ≥ k₀` and `h ∈ H_k`, where
`F_k(h) = R̂_S(h) + R_m(H_k) + sqrt(log k / m)`; so SRM only needs indices `k ≤ k₀`. -/
theorem srm_zero_empirical_error_truncation {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1)) (m : ℕ)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (S : Fin m → X) (k₀ : ℕ) (hk₀ : 1 ≤ k₀) (h₀ : X → ℝ) (hh₀ : h₀ ∈ Hk k₀)
    (hzero : EmpiricalError S c h₀ = 0) :
    ∀ k, k₀ ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S c h₀ + RademacherComplexity D (Hk k₀) m + Real.sqrt (Real.log k₀ / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m) := by sorry

end FoundationsML.ModelSelection
