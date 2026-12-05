-- Prove2me | solution 1 for Nonadditivity.SMFiniteTilt.wide_effects_of_means
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:26:16.950677+00:00
-- url     : https://prove2.me/submissions/7e3340de-3f0a-4e25-a99c-35c23354da52

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_32.hex_48.Def_CapacityGap_CatalogueSharpParameters
import Definitions.hex_c4.hex_0f.Def_CapacityGap_QualitativeWideParameters
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_c5.hex_1f.Thm_Nonadditivity_MaskAffinity_adjacent_domination
import Theorems.hex_9d.hex_4d.Thm_Nonadditivity_SMFiniteBin_original_mask_test
import Theorems.hex_3f.hex_72.Thm_Nonadditivity_SMFiniteBin_spectral_defect_bounds

namespace Nonadditivity.SMFiniteContact
end Nonadditivity.SMFiniteContact

namespace Nonadditivity.SMPhysicalSecants
end Nonadditivity.SMPhysicalSecants

/-! The finite spectral-defect budget for the revised original-mask tests. -/

open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Affinity Collision Entropy Finset MaskDerivative PhysicalSprinkling SMFiniteBin
open scoped Matrix ComplexOrder MatrixOrder

theorem solution {p m : ℕ} [NeZero p] {d I : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d] [Fintype I]
    (S : PhysicalSprinkling.System p m d) (ρ : DensityMatrix d)
    (mask : I → Fin m → Bool) (site : I → Fin m) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    {K x ω : ℝ} (hK : 0 < K) (hx : 0 ≤ x) (hω : 0 < ω) (hω' : ω ≤ 1)
    (width : 125*x ≤ ω^4)
    (collisionMean : (∑ i, w i * (collision
      ((MaskAction.conditionalChannel (Function.update (mask i) (site i) true) S.U).output ρ)
      ((MaskAction.conditionalChannel (mask i) S.U).output ρ) / K)) ≤ 1+7*x)
    (divergenceMean : Real.logb 2 K-2*x ≤ ∑ i,w i*(relativeEntropy
      ((MaskAction.conditionalChannel (Function.update (mask i) (site i) true) S.U).output ρ)
      ((MaskAction.conditionalChannel (mask i) S.U).output ρ)/Real.log 2)) :
    let original i := MaskAction.conditionalChannel (mask i) S.U
    let restored i := MaskAction.conditionalChannel (Function.update (mask i) (site i) true) S.U
    ∃ L : I → Mat d, (∀ i, 0 ≤ L i ∧ L i ≤ (2:ℝ)^(-ω) • (1 : Mat d) ∧
      (original i).map (L i) ≤ K⁻¹ • (1 : Mat d) ∧ (restored i).map (L i) = L i) ∧
      (∑ i, w i*(1-(((restored i).output ρ).matrix * L i).trace.re)) ≤ 3*ω := by
  intro original restored
  let a i := (restored i).output ρ
  let b i := (original i).output ρ
  let τ i := collision (a i) (b i)/K
  let E i := relativeEntropy (a i) (b i)/Real.log 2
  let Δ i := ∑ r, SMBinWidth.pairMass (a i) (b i) r *
    SMBinWidth.defect (SMBinWidth.mismatch (a i) (b i) K r)
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have each (i : I) := SMFiniteBin.spectral_defect_bounds (a i) (b i) hK
    (MaskAffinity.adjacent_domination S.U (mask i) (site i) ρ)
  have nonneg : 0 ≤ ∑ i, w i*Δ i := sum_nonneg fun i _ => mul_nonneg (hw i) (each i).1
  have avg : 2*(∑ i, w i*Δ i) ≤ (∑ i,w i*τ i)-1 -
      Real.log 2*((∑ i,w i*E i)-Real.logb 2 K) := by
    have bound (i : I) : 2*Δ i ≤ τ i-1-Real.log 2*(E i-Real.logb 2 K) := by
      have e := (each i).2.1.trans (each i).2.2
      change Δ i ≤ (τ i-1-Real.log 2*(E i-Real.logb 2 K))/2 at e
      linarith only [e]
    calc
      _ = ∑ i,w i*(2*Δ i) := by simp only [mul_left_comm (w _) 2,←mul_sum]
      _ ≤ ∑ i,w i*(τ i-1-Real.log 2*(E i-Real.logb 2 K)) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (hw i)
      _ = _ := by
        simp only [mul_sub,mul_one,Finset.sum_sub_distrib,mul_left_comm (w _) (Real.log 2),
          ←mul_sum,←sum_mul,hn,one_mul]
  change (∑ i,w i*τ i) ≤ 1+7*x at collisionMean
  change Real.logb 2 K-2*x ≤ ∑ i,w i*E i at divergenceMean
  have small : ∑ i,w i*Δ i ≤ 5*x := by
    nlinarith only [avg,collisionMean,hx,mul_le_mul_of_nonneg_left divergenceMean log2.le,
      mul_le_mul_of_nonneg_right (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9]) hx]
  obtain ⟨L, pack, hit⟩ := SMFiniteBin.original_mask_test S ρ mask site w hw hn hK hω hω'
  change (2:ℝ)^(-ω)*(max (1-5*Real.sqrt (∑ i,w i*Δ i)/ω) 0)^2 ≤
    ∑ i,w i*((a i).matrix*L i).trace.re at hit
  refine ⟨L,pack,?_⟩
  have root : 5*Real.sqrt (∑ i,w i*Δ i) ≤ ω^2 := by
    nlinarith only [Real.sq_sqrt nonneg,Real.sqrt_nonneg (∑ i,w i*Δ i),sq_nonneg ω,small,width,
      sq_nonneg (5*Real.sqrt (∑ i,w i*Δ i)-ω^2)]
  have dv : 5*Real.sqrt (∑ i,w i*Δ i)/ω ≤ ω := (div_le_iff₀ hω).mpr (by nlinarith only [root])
  have tail : 1-ω ≤ max (1-5*Real.sqrt (∑ i,w i*Δ i)/ω) 0 :=
    (sub_le_sub_left dv 1).trans (le_max_left _ _)
  have factor : 1-ω ≤ (2:ℝ)^(-ω) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [Real.add_one_le_exp (Real.log 2 * -ω),
      mul_le_mul_of_nonneg_right (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9]) hω.le]
  have absorb : 1-3*ω ≤ ∑ i,w i*((a i).matrix*L i).trace.re := by
    apply le_trans _ hit
    calc
      _ ≤ (1-ω)*(1-ω)^2 := by nlinarith only [sq_nonneg ω,mul_nonneg (sq_nonneg ω) (sub_nonneg.mpr hω')]
      _ ≤ _ := mul_le_mul factor (pow_le_pow_left₀ (sub_nonneg.mpr hω') tail 2) (sq_nonneg _)
        (Real.rpow_nonneg (by norm_num) _)
  change (∑ i,w i*(1-((a i).matrix*L i).trace.re)) ≤ _
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hn]
  linarith only [absorb]
