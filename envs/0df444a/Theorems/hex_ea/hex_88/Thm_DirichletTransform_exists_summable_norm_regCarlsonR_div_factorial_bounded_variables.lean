-- Prove2me | Theorems.hex_ea.hex_88.Thm_DirichletTransform_exists_summable_norm_regCarlsonR_div_factorial_bounded_variables
-- name    : DirichletTransform.exists_summable_norm_regCarlsonR_div_factorial_bounded_variables
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:58.079322+00:00
-- url     : https://prove2.me/theorems/ea884c30-94a6-5c0f-a092-073e85f7480e
-- title:
--   Dirichlet Transform: exists summable norm reg Carlson R div factorial bounded variables
-- statement:
--   A summable majorant uniform in compact parameter sets and bounded node vectors.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Estimates.lean#L121-L190
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Estimates.lean#L121-L190

module
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Definitions.hex_6a.hex_9e.Def_Pochhammer_Estimates
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
set_option autoImplicit true
@[expose] public section
open Complex Finset ProbabilityTheory Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.exists_summable_norm_regCarlsonR_div_factorial_bounded_variables
    {K : Set (ι → ℂ)} (hK : IsCompact K) {Z : ℝ} (hZ : 0 ≤ Z) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ n b, b ∈ K → ∀ z : ι → ℂ, (∑ i, ‖z i‖) ≤ Z →
      ‖(Nat.factorial n : ℂ)⁻¹ * regCarlsonR n z b‖ ≤ M n := by sorry
