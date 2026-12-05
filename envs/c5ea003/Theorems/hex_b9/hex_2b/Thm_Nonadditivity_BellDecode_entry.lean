-- Prove2me | Theorems.hex_b9.hex_2b.Thm_Nonadditivity_BellDecode_entry
-- name    : Nonadditivity.BellDecode.entry
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:02:02.8739+00:00
-- url     : https://prove2.me/theorems/b92b6cde-c484-5a03-a220-8d2961d2db0e
-- title:
--   A diagonal law in the flagged Bell basis has zero entries between distinct flags
-- statement:
--   A diagonal law in the flagged Bell basis has zero entries between distinct flags. Each diagonal flag block is the weighted sum of the Bell projectors for that flag.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/BellDecode.lean#L15-L33

import Definitions.hex_8f.hex_6d.Def_CapacityGap_BellDecode
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Diagonalization of every physical flagged Bell output in one fixed unitary basis. -/

open Nonadditivity
open Nonadditivity.BellDecode
open Finset Entropy Channels BellColumns
open scoped Classical Matrix Kronecker
variable {d G F : Type*} [Fintype d] [Nonempty d] [Fintype G] [DecidableEq G]
  [Fintype F] [DecidableEq F] (W : G → Matrix d d ℂ)
  (orth : ∀ a b, ((W a)ᴴ*W b).trace=if a=b then (Fintype.card d:ℂ) else 0) (e : (d×d) ≃ G)

theorem Nonadditivity.BellDecode.entry (w : F×G → ℝ) (s t : F) (x y : G) :
    ((basis (F:=F) W orth e : Matrix (F×G) (F×G) ℂ)*Matrix.diagonal (fun z => (w z:ℂ))*
      (star (basis (F:=F) W orth e) : Matrix (F×G) (F×G) ℂ)) (s,x) (t,y) =
      if s=t then ∑ u, (w (s,u):ℂ)*projector W u (e.symm x) (e.symm y) else 0 := by sorry
