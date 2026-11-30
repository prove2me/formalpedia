-- Prove2me | Theorems.hex_f1.hex_98.Thm_ProbabilityTheory_iIndepFun_ae_pos_sum_gamma
-- name    : ProbabilityTheory.iIndepFun.ae_pos_sum_gamma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:24:44.260994+00:00
-- url     : https://prove2.me/theorems/f1984f3a-78ae-5708-93ef-cf6d6d4f15fe
-- title:
--   i Indep Fun: ae pos sum gamma
-- statement:
--   The denominator in the Gamma-ratio construction is almost surely strictly positive.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L261-L266
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L261-L266

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Definitions.hex_00.hex_15.Def_Dirichlet_Gamma
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal Classical
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
variable [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ι → Ω → ℝ} {b : ι → ℝ} {r : ℝ}

theorem ProbabilityTheory.iIndepFun.ae_pos_sum_gamma
    (h : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gammaMeasure (b i) r) P)
    (hb : b ∈ mvRealBetaDomain) (hr : 0 < r) :
    ∀ᵐ ω ∂P, 0 < ∑ i, X i ω := by sorry
