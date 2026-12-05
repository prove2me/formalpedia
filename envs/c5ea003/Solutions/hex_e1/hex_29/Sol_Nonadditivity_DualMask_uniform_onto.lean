-- Prove2me | solution 1 for Nonadditivity.DualMask.uniform_onto
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:16:40.407047+00:00
-- url     : https://prove2.me/submissions/ea68b516-d97f-46bc-a242-662006bd7d57

import Definitions.hex_2e.hex_5b.Def_CapacityGap_DualMask
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Physical displacement coordinates for the masked channel, with its Heisenberg sign. -/

open Nonadditivity
open Nonadditivity.DualMask
open Finset CoreTensor Channels
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I d : Type*} [Fintype I] [DecidableEq I] [Fintype d] [DecidableEq d] [Nonempty d]
local notation "E" => I → ZMod p

theorem solution {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (s : G →+ H) (hs : Function.Surjective s) (F : H → ℂ) :
    (∑ g, F (s g))/(Fintype.card G : ℂ) = (∑ h, F h)/(Fintype.card H : ℂ) := by
  classical
  let c := (univ.filter (fun g : G => s g=0)).card
  have hf (h : H) : (univ.filter (fun g : G => s g=h)).card=c :=
    AddMonoidHom.card_fiber_eq_of_mem_range s (hs h) (hs 0)
  have sum' (f : H → ℂ) : (∑ g, f (s g)) = (c:ℂ)*(∑ h, f h) := by
    calc
      _ = ∑ g, ∑ h, if s g=h then f h else 0 := by simp
      _ = ∑ h, ∑ g, if s g=h then f h else 0 := sum_comm
      _ = ∑ h, (c:ℂ)*f h := by
        apply sum_congr rfl
        intro h _
        rw [←sum_filter]
        simp [hf]
      _ = _ := (Finset.mul_sum ..).symm
  have total : (Fintype.card G:ℂ) = c * Fintype.card H := by simpa using sum' (fun _ => 1)
  rw [sum',total]
  have hc : (c:ℂ) ≠ 0 := by
    intro e
    rw [e,zero_mul] at total
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) total
  field_simp
