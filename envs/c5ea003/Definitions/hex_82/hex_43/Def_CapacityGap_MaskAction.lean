-- Prove2me | Definitions.hex_82.hex_43.Def_CapacityGap_MaskAction
-- name    : CapacityGap_MaskAction
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:57:23.173758+00:00
-- url     : https://prove2.me/theorems/82431650-2b02-5e81-b2bf-6a7e5f62957d
-- title:
--   Fourier action of a uniform displacement on the coordinates omitted by a mask
-- statement:
--   Fourier action of a uniform displacement on the coordinates omitted by a mask.
--
--   The channel conditional on a fixed mask. Its Kraus index is a full random word whose retained displacement coordinates are set to zero.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskAction.lean

import Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged
import Definitions.hex_48.hex_ff.Def_CapacityGap_RandomForm
import Definitions.hex_de.hex_0f.Def_CapacityGap_Tilt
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
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Fourier action of a uniform displacement on the coordinates omitted by a mask. -/
noncomputable section
namespace Nonadditivity.MaskAction
open scoped Matrix

variable {p m : ℕ} [NeZero p]

def erase (b : Fin m → Bool) (x : Fin m → ZMod p) : Fin m → ZMod p :=
  fun i => if b i then 0 else x i



open Channels

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The channel conditional on a fixed mask. Its Kraus index is a full random
word whose retained displacement coordinates are set to zero. -/
def conditionalChannel (b : Fin m → Bool) (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) :=
  KrausChannel.uniformUnitary (fun y => U (erase b y))





end Nonadditivity.MaskAction


