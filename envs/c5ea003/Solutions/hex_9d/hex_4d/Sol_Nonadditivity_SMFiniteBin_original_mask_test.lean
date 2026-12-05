-- Prove2me | solution 1 for Nonadditivity.SMFiniteBin.original_mask_test
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:25:10.827582+00:00
-- url     : https://prove2.me/submissions/df832f9e-200a-43c2-bd66-8ec94f123497

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_c5.hex_1f.Thm_Nonadditivity_MaskAffinity_adjacent_domination
import Theorems.hex_7c.hex_cd.Thm_Nonadditivity_MaskCore_projective_twirl_commutes
import Theorems.hex_96.hex_da.Thm_Nonadditivity_MaskIntersection_compose
import Theorems.hex_e5.hex_53.Thm_Nonadditivity_SMFiniteBin_match_from_defect
import Theorems.hex_49.hex_1c.Thm_Nonadditivity_SMFiniteBin_spectral_test

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-!
# Concrete finite-dimensional channels

Channels are finite rectangular Kraus families satisfying the actual matrix
completeness equation. Positivity, trace preservation, ancilla positivity,
composition, tensor products and conjugate channels are proved from that data.
No abstract channel-property hypotheses are used to establish these facts.
-/

noncomputable section

namespace Nonadditivity.Channels

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix
open Nonadditivity.Entropy

variable {ι ο κ μ ν η : Type*}



namespace KrausChannel

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]












































































end KrausChannel

section Operations

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
variable [Fintype κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]

namespace KrausChannel

















end KrausChannel
end Operations

end Nonadditivity.Channels

end

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]




















theorem mix_row (U V : unitary (Mat d)) (i : d) : ∑ j, mix U V i j = 1 := by
  let B := star U * V
  have h := congrArg (fun A : Mat d => A i i) (Unitary.coe_mul_star_self B)
  simp only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Complex.mul_conj, Matrix.one_apply_eq] at h
  unfold mix
  change (∑ j, Complex.normSq ((B : Mat d) i j)) = 1
  exact_mod_cast h












































end Nonadditivity.Affinity

end

noncomputable section
namespace Nonadditivity.MaskCore
open Channels Entropy
open scoped Matrix MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]




/-- The core Kraus commutation used in logarithmic-window packing holds
for every actual mask of a projective Weyl family. -/
theorem mask_core_commutes {p m : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Mat d))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Mat d) * U z = c • (U (y+z) : Mat d))
    (b : Fin m → Bool) (a : DensityMatrix d) (y : Fin m → ZMod p) :
    Commute ((MaskAction.conditionalChannel b U).output a).matrix
      ((MaskAction.conditionalChannel b U).kraus y) := by
  apply projective_twirl_commutes
  intro x z
  have h : MaskAction.erase b (x+z) = MaskAction.erase b x + MaskAction.erase b z := by
    funext j
    cases h : b j <;> simp [MaskAction.erase, h]
  rw [h]
  exact hmul _ _







end Nonadditivity.MaskCore

end

/-! Finite single-coordinate tests on the original mask, in bits. -/
noncomputable section
namespace Nonadditivity.SMFiniteBin
open Affinity Entropy Channels SMBinWidth
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem pairMass_nonneg (a b : DensityMatrix d) (r : d × d) : 0 ≤ pairMass a b r :=
  mul_nonneg (a.weights_nonneg _) (Complex.normSq_nonneg _)















end Nonadditivity.SMFiniteBin

end

/-! Finite single-coordinate tests on the original mask, in bits. -/

open Nonadditivity
open Nonadditivity.SMFiniteBin
open Affinity Entropy Channels SMBinWidth
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution {p m : ℕ} [NeZero p] [Nonempty d] {I : Type*} [Fintype I]
    (S : PhysicalSprinkling.System p m d) (ρ : DensityMatrix d)
    (mask : I → Fin m → Bool) (site : I → Fin m)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    {K ω : ℝ} (hK : 0 < K) (hω : 0 < ω) (hω1 : ω ≤ 1) :
    let original := fun i => MaskAction.conditionalChannel (mask i) S.U
    let restored := fun i => MaskAction.conditionalChannel (Function.update (mask i) (site i) true) S.U
    let a := fun i => (restored i).output ρ
    let b := fun i => (original i).output ρ
    let Δ := ∑ i, w i * ∑ r, pairMass (a i) (b i) r * defect (mismatch (a i) (b i) K r)
    ∃ L : I → Mat d,
      (∀ i, 0 ≤ L i ∧ L i ≤ (2:ℝ)^(-ω) • (1 : Mat d) ∧
        (original i).map (L i) ≤ K⁻¹ • (1 : Mat d) ∧ (restored i).map (L i) = L i) ∧
      (2:ℝ)^(-ω) * (max (1 - 5*Real.sqrt Δ/ω) 0)^2 ≤
        ∑ i, w i * ((a i).matrix * L i).trace.re := by
  classical
  intro original restored a b Δ
  have maskId (i : I) : (fun j => mask i j && Function.update (mask i) (site i) true j) = mask i := by
    funext j
    by_cases same : j = site i
    · subst j; simp
    · rw [Function.update_of_ne same]; simp
  have erases (i : I) : (original i).output (a i) = b i := by
    rw [show (original i).output (a i) = _ from
      MaskIntersection.compose S.U S.W S.card S.orth S.conj _ _ ρ, maskId]
  have fixes (i : I) : (restored i).output (b i) = b i := by
    rw [show (restored i).output (b i) = _ from
      MaskIntersection.compose S.U S.W S.card S.orth S.conj _ _ ρ]
    simpa only [Bool.and_comm] using congrArg
      (fun mask => (MaskAction.conditionalChannel mask S.U).output ρ) (maskId i)
  have tests (i : I) := spectral_test (original i) (a i) hK hω
    (MaskCore.mask_core_commutes S.U S.mul _ _) (D:=(p:ℝ)) (by
      rw [erases]; exact MaskAffinity.adjacent_domination S.U _ _ ρ)
  simp only [erases] at tests
  choose L lo hi pack comm hit using tests
  refine ⟨L, fun i => ⟨lo i, hi i, pack i, ?_⟩, ?_⟩
  · have hcomm (y) := comm i ((restored i).kraus y) (MaskCore.mask_core_commutes S.U S.mul _ ρ y)
      (by rw [←fixes i]; exact MaskCore.mask_core_commutes S.U S.mul _ (b i) y)
    let T := restored i
    have unital : T.map 1 = 1 := by
      have weights : (∑ _ : Fin m → ZMod p, ((1/(Fintype.card (Fin m → ZMod p):ℝ):ℝ):ℂ)) = 1 := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Complex.ofReal_div,Complex.ofReal_one,
          Complex.ofReal_natCast]
        field_simp [Fintype.card_ne_zero]
      have cancel (y : Fin m → ZMod p) : (S.U y : Mat d)*(S.U y : Mat d)ᴴ = 1 := Unitary.coe_mul_star_self _
      simp only [T,restored,MaskAction.conditionalChannel,KrausChannel.uniformUnitary,
        KrausChannel.randomUnitary_map,Matrix.mul_one,cancel,←Finset.sum_smul,weights,one_smul]
    calc
      _ = ∑ y, L i*(T.kraus y*1*(T.kraus y)ᴴ) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Matrix.mul_one, ←Matrix.mul_assoc, (hcomm y).eq]
      _ = L i*T.map 1 := by simp only [KrausChannel.map, Matrix.mul_sum]
      _ = L i := by rw [unital,Matrix.mul_one]
  · let mass (j : I × (d × d)) := w j.1 * pairMass (a j.1) (b j.1) j.2
    let ξ (j : I × (d × d)) := mismatch (a j.1) (b j.1) K j.2
    have mw (j) : 0 ≤ mass j := mul_nonneg (hw _) (pairMass_nonneg _ _ _)
    have norm : ∑ j, mass j = 1 := by simp only [Fintype.sum_prod_type, mass, ←Finset.mul_sum,
      pairMass, mix_row, mul_one, DensityMatrix.weights_sum, hn]
    have h := match_from_defect mass ξ mw norm hω hω1
    have regroup (g : I → d × d → ℝ) : ∑ j, mass j * g j.1 j.2 =
        ∑ i, w i * ∑ r, pairMass (a i) (b i) r * g i r := by
      rw [Fintype.sum_prod_type]; simp only [mass, mul_assoc, Finset.mul_sum]
    rw [regroup (fun i r => defect (mismatch (a i) (b i) K r)),
      regroup (fun i r => max (1-|mismatch (a i) (b i) K r|/ω) 0)] at h
    let M := fun i => matchProb (a i) (b i) K ω
    let mean := ∑ i, w i * M i
    have hsq := pow_le_pow_left₀ (le_max_right _ 0) h 2
    change _ ≤ mean^2 at hsq
    have var := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => mul_nonneg (hw i) (sq_nonneg (M i - mean)))
    have term (i : I) : w i*(M i-mean)^2 = w i*(M i)^2 - (w i*M i)*(2*mean) + w i*mean^2 := by ring
    simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ←Finset.sum_mul, hn, one_mul] at var
    change 0 ≤ ((∑ i, w i * (M i)^2) - mean * (2*mean)) + mean^2 at var
    have average : mean^2 ≤ ∑ i, w i*(M i)^2 := by linarith only [var]
    calc
      _ ≤ (2:ℝ)^(-ω) * ∑ i, w i*(M i)^2 :=
        mul_le_mul_of_nonneg_left (hsq.trans average) (Real.rpow_nonneg (by norm_num) _)
      _ = ∑ i, w i*((2:ℝ)^(-ω) * (M i)^2) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hit i) (hw i)
