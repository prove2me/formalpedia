-- Prove2me | solution 1 for Nonadditivity.QueryAccounting.thinning
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:22:11.313508+00:00
-- url     : https://prove2.me/submissions/959c79fc-1696-4018-9845-7a07b763c76b

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_5e.hex_fe.Def_CapacityGap_QueryAccounting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Binomial variance and a tail bound for regular coordinate masks.
The dimension of a single channel use is the only scale in the estimate. -/
noncomputable section
namespace Nonadditivity.MaskCounts
open MaskDerivative Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool






theorem one (v : ℝ) (i : Fin m) : mean (indicator i) v = v := by
  simpa [mean,bit,indicator] using Tilt.supportSurvival v ({i}:Finset (Fin m))











end Nonadditivity.MaskCounts

end

/-! Unnormalized eligible-query accounting for the later sprinkling step. -/

open Nonadditivity
open Nonadditivity.QueryAccounting
open Finset MaskDerivative PhysicalSprinkling SprinkledMask MaskCounts
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool

theorem solution (C : Mask → Finset (Fin m)) (l t : ℝ) (f : Mask → Fin m → ℝ) :
    average C l t (fun b _ i => f b i) =
      (1-t)*mean (fun b => ∑ i, if i∈C b then 0 else f b i) l := by
  have old (i : Fin m) (a : ℝ) :
      mean (fun c : Mask => if c i then 0 else a) t = (1-t)*a := by
    have single := MaskCounts.one t i
    have mass := MaskCounts.normalized (m:=m) t
    let w (b : Mask) := ∏ j,bit t (b j)
    have eq (b : Mask) : w b*(if b i then 0 else a)=(w b-w b*indicator i b)*a := by
      cases h : b i <;> simp [h,indicator]
    change (∑ b,w b*(if b i then 0 else a)) = _
    simp only [eq,← Finset.sum_mul,Finset.sum_sub_distrib]
    change ((∑ b : Mask,∏ j,bit t (b j))-mean (indicator i) t)*a = _
    rw [mass,single]
  have inner (b : Mask) : mean (fun c => ∑ i, if joinMask (bits (C b)) c i then 0 else f b i) t =
      (1-t)*∑ i, if i∈C b then 0 else f b i := by
    unfold mean
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases inside : i∈C b
    · simp [bits,joinMask,inside]
    · simpa only [bits,joinMask,decide_eq_false inside,Bool.false_or,if_neg inside,mean] using old i (f b i)
  unfold average
  simp_rw [inner]
  let G (b : Mask) : ℝ := ∑ i, if i∈C b then 0 else f b i
  change (∑ b, (∏ i, bit l (b i))*((1-t)*G b)) = (1-t)*∑ b,(∏ i, bit l (b i))*G b
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring
