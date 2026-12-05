-- Prove2me | Definitions.hex_aa.hex_6f.Def_CapacityGap_MaskAffinity
-- name    : CapacityGap_MaskAffinity
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:57:46.423856+00:00
-- url     : https://prove2.me/theorems/aa6f7f5b-9e1e-50cf-802d-a98390dad861
-- title:
--   Domination of adjacent physical masked-channel outputs
-- statement:
--   Domination of adjacent physical masked-channel outputs.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskAffinity.lean

import Definitions.hex_82.hex_43.Def_CapacityGap_MaskAction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Matrix.Order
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

/-! Domination of adjacent physical masked-channel outputs. -/
noncomputable section
namespace Nonadditivity.MaskAffinity
open Channels Entropy MaskAction
open scoped MatrixOrder Matrix ComplexOrder

variable {p m : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
abbrev Mat (d : Type*) := Matrix d d ℂ



end Nonadditivity.MaskAffinity


