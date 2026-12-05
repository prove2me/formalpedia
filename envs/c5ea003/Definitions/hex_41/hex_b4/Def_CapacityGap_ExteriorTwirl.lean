-- Prove2me | Definitions.hex_41.hex_b4.Def_CapacityGap_ExteriorTwirl
-- name    : CapacityGap_ExteriorTwirl
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:57:46.351949+00:00
-- url     : https://prove2.me/theorems/41b427a9-eab8-5e3d-8d08-e302ba6a570b
-- title:
--   Exact reduction of all masked Kraus maps to the exterior coordinates of
-- statement:
--   Exact reduction of all masked Kraus maps to the exterior coordinates of
--   a fixed core, including the empty exterior. The input matrix is unrestricted.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ExteriorTwirl.lean

import Definitions.hex_82.hex_43.Def_CapacityGap_MaskAction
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

/-! Exact reduction of all masked Kraus maps to the exterior coordinates of
a fixed core, including the empty exterior. The input matrix is unrestricted. -/
noncomputable section
namespace Nonadditivity.ExteriorTwirl
open Channels
open scoped Matrix
variable {m r p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]

def extend (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S}) (x : Fin r → ZMod p) :
    Fin m → ZMod p := fun i => if hi : i ∈ S then 0 else x (e.symm ⟨i,hi⟩)

def liftMask (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S}) (b : Fin r → Bool) :
    Fin m → Bool := fun i => if hi : i ∈ S then true else b (e.symm ⟨i,hi⟩)







end Nonadditivity.ExteriorTwirl


