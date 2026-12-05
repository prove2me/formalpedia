-- Prove2me | solution 1 for Nonadditivity.ExteriorTwirl.conditional_map
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:17:44.41918+00:00
-- url     : https://prove2.me/submissions/f3341f6c-6c14-4d79-a3cc-3798868fa75f

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_5e.hex_e0.Thm_Nonadditivity_ExteriorTwirl_uniform_pullback

/-! Exact reduction of all masked Kraus maps to the exterior coordinates of
a fixed core, including the empty exterior. The input matrix is unrestricted. -/

open Nonadditivity
open Nonadditivity.ExteriorTwirl
open Channels
open scoped Matrix
variable {m r p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]

theorem solution (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S})
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (b : Fin r → Bool) (X : Matrix d d ℂ) :
    (MaskAction.conditionalChannel (liftMask S e b) U).map X =
      (MaskAction.conditionalChannel b (fun x => U (extend S e x))).map X := by
  classical
  let split := (Equiv.piEquivPiSubtypeProd (fun i : Fin m => i ∈ S) (fun _ => ZMod p)).trans
    ((Equiv.refl _).prodCongr (Equiv.arrowCongr e.symm (Equiv.refl (ZMod p))))
  have out (y : Fin m → ZMod p) (j : Fin r) : (split y).2 j = y (e j).1 := rfl
  have maps (y : Fin m → ZMod p) : MaskAction.erase (liftMask S e b) y =
      extend S e (MaskAction.erase b (split y).2) := by
    funext i
    by_cases h : i ∈ S
    · simp [MaskAction.erase,liftMask,extend,h]
    · simp [MaskAction.erase,liftMask,extend,h,out]
  let u (x : Fin r → ZMod p) := U (extend S e (MaskAction.erase b x))
  have same : (fun y => U (MaskAction.erase (liftMask S e b) y)) = fun y => u (split y).2 :=
    funext fun y => congrArg U (maps y)
  change (KrausChannel.uniformUnitary _).map X = (KrausChannel.uniformUnitary u).map X
  rw [same]
  exact uniform_pullback split u X
