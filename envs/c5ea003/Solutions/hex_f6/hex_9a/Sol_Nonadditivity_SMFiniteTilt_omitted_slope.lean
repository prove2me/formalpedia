-- Prove2me | solution 1 for Nonadditivity.SMFiniteTilt.omitted_slope
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:25:46.844611+00:00
-- url     : https://prove2.me/submissions/9be682a4-00ce-4066-9bd2-f144bbd494a0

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
import Definitions.hex_8e.hex_cc.Def_CapacityGap_SMFiniteBin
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
import Theorems.hex_b3.hex_4e.Thm_Nonadditivity_MaskDerivative_eligible_slope
import Theorems.hex_fe.hex_76.Thm_Nonadditivity_MaskIncrement_adjacent_entropy

/-! Differentiating the independent mask distribution. All derivatives here
are polynomial identities, including at the endpoints. -/
namespace Nonadditivity.MaskDerivative
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]









private theorem coordinate (p : ℝ) (f : (I → Bool) → ℝ) (i : I) :
    (∑ b : I → Bool, Nonadditivity.MaskDerivative.omitWeight p i b * (if b i then (1:ℝ) else -1) * f b) =
      mean (increment f i) p := by
  classical
  let E := Equiv.funSplitAt i Bool
  let form (x : Bool) (a : {j : I // j ≠ i} → Bool) := E.symm (x,a)
  have at_i (x) (a) : form x a i = x := by simp [form, E]
  have elsewhere (x) (a) (j : I) (h : j ≠ i) : form x a j = a ⟨j,h⟩ := by
    simp [form,E,h]
  have upd (x y) (a) : Function.update (form x a) i y = form y a := by
    funext j
    by_cases h : j = i
    · subst j; simp [at_i]
    · simp [Function.update_of_ne h, elsewhere _ _ _ h]
  have om (x) (a) : Nonadditivity.MaskDerivative.omitWeight p i (form x a) = Nonadditivity.MaskDerivative.omitWeight p i (form false a) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [elsewhere _ _ _ (Finset.ne_of_mem_erase hj)]
  have mass (x) (a) : (∏ j, bit p (form x a j)) = bit p x * Nonadditivity.MaskDerivative.omitWeight p i (form false a) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), at_i, ← om x a]
    rfl
  unfold mean
  rw [← E.symm.sum_comp, ← E.symm.sum_comp (fun b => (∏ j, bit p (b j)) * increment f i b),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change Nonadditivity.MaskDerivative.omitWeight p i (form true a) * _ * _ + Nonadditivity.MaskDerivative.omitWeight p i (form false a) * _ * _ = _
  simp only [show ∀ x, E.symm (x,a) = form x a from fun _ => rfl, increment, upd, at_i, om true]
  rw [mass true a, mass false a]
  simp only [bit, if_true, Bool.false_eq_true, if_false]
  ring

theorem mean_hasDerivAt (f : (I → Bool) → ℝ) (p : ℝ) :
    HasDerivAt (mean f) (∑ i, mean (increment f i) p) p := by
  have db (x : Bool) : HasDerivAt (fun s => bit s x) (if x then 1 else -1) p := by
    cases x
    · simpa [bit] using (hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p)
    · simpa [bit] using hasDerivAt_id p
  have h := HasDerivAt.fun_sum (u := (univ : Finset (I → Bool))) (fun b _ =>
    (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => db (b i))).mul_const (f b))
  convert h using 1
  simp only [smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => (coordinate p f i).symm)







end
end Nonadditivity.MaskDerivative

/-! Enlarged-mask entropy comparisons for actual Kraus outputs of one fixed
input. The core can depend on the first mask. -/
noncomputable section
namespace Nonadditivity.PhysicalSprinkling
open Entropy Channels Finset MaskDerivative SprinkledMask Contact
open scoped Matrix
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool
local notation "V" => Fin m → ZMod p










variable (P : System p m d) (ρ : DensityMatrix d)







theorem eligible_identity (b : Mask) (i : Fin m) (hi : b i=false) :
    Affinity.relativeEntropy (state P ρ (Function.update b i true)) (state P ρ b) =
      deficit P ρ (Function.update b i true)-deficit P ρ b := by
  have h := MaskIncrement.adjacent_entropy P.U P.W P.card P.orth P.conj P.mul b i ρ
  change Affinity.relativeEntropy (state P ρ (Function.update b i true)) (state P ρ (Function.update b i false)) =
    (state P ρ (Function.update b i false)).vonNeumann-(state P ρ (Function.update b i true)).vonNeumann at h
  rw [← hi,Function.update_eq_self] at h
  unfold deficit
  linarith only [h]



end Nonadditivity.PhysicalSprinkling

end

/-! Passing from the original-mask slope and collision bounds to the finite
rejection estimate for the single-coordinate test on its normalized law. -/

open Nonadditivity
open Nonadditivity.SMFiniteTilt
open SMFiniteBin Entropy Affinity SMBinWidth PhysicalSprinkling MaskDerivative Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {p m : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

theorem solution (P : System p m d) (ρ : DensityMatrix d) (hm : 0 < m)
    {l : ℝ} (hl : l < 1) :
    let a := fun j : (Fin m → Bool) × Fin m => state P ρ (Function.update j.1 j.2 true)
    let b := fun j : (Fin m → Bool) × Fin m => state P ρ j.1
    let h := fun v => mean (deficit P ρ) v / ((m:ℝ)*Real.log 2)
    (∑ j, omittedWeight l j*(relativeEntropy (a j) (b j)/Real.log 2)) = deriv h l := by
  intro a b h
  have mpos : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have wpos := sub_pos.mpr hl
  have logpos := Real.log_pos (by norm_num : (1:ℝ)<2)
  have tangent : deriv h l = deriv (mean (deficit P ρ)) l / ((m:ℝ)*Real.log 2) :=
    (((mean_hasDerivAt (deficit P ρ) l).differentiableAt.hasDerivAt).div_const _).deriv
  let d' (T : Fin m → Bool) (i : Fin m) := deficit P ρ (Function.update T i true)-deficit P ρ T
  have derive := eligible_slope (deficit P ρ) l
  have terms (T : Fin m → Bool) (i : Fin m) :
      omittedWeight l (T,i)*(relativeEntropy (a (T,i)) (b (T,i))/Real.log 2) =
      (Tilt.maskMass l T*(if T i then 0 else d' T i))/((m:ℝ)*(1-l)*Real.log 2) := by
    cases hb : T i
    · simp only [omittedWeight, hb, Bool.false_eq_true, if_false, a, b,
        eligible_identity P ρ T i hb, d']
      field_simp [mpos.ne', wpos.ne', logpos.ne']
    · simp [omittedWeight, hb]
  rw [Fintype.sum_prod_type]
  simp_rw [terms]
  simp only [← Finset.sum_div, ← Finset.mul_sum]
  change mean (fun T => ∑ i, if T i then 0 else d' T i) l / _ = _
  rw [derive,tangent]
  field_simp [mpos.ne', wpos.ne', logpos.ne']
