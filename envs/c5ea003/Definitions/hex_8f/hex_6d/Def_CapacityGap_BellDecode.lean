-- Prove2me | Definitions.hex_8f.hex_6d.Def_CapacityGap_BellDecode
-- name    : CapacityGap_BellDecode
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:57:52.902133+00:00
-- url     : https://prove2.me/theorems/8f6dcb4c-f82b-5061-9fe1-2ff989fe61ff
-- title:
--   Diagonalization of every physical flagged Bell output in one fixed unitary basis
-- statement:
--   Diagonalization of every physical flagged Bell output in one fixed unitary basis.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/BellDecode.lean

import Definitions.hex_c2.hex_63.Def_CapacityGap_BellColumns
import Definitions.hex_da.hex_21.Def_CapacityGap_BellTensor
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
noncomputable section
namespace Nonadditivity.BellDecode
open Finset Entropy Channels BellColumns
open scoped Classical Matrix Kronecker
variable {d G F : Type*} [Fintype d] [Nonempty d] [Fintype G] [DecidableEq G]
  [Fintype F] [DecidableEq F] (W : G → Matrix d d ℂ)
  (orth : ∀ a b, ((W a)ᴴ*W b).trace=if a=b then (Fintype.card d:ℂ) else 0) (e : (d×d) ≃ G)

def basis := BellTensor.tensorUnitary (1:unitary (Matrix F F ℂ)) (decoder W orth e)



end Nonadditivity.BellDecode


