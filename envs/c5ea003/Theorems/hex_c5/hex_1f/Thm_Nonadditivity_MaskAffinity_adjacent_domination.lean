-- Prove2me | Theorems.hex_c5.hex_1f.Thm_Nonadditivity_MaskAffinity_adjacent_domination
-- name    : Nonadditivity.MaskAffinity.adjacent_domination
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:18:33.278611+00:00
-- url     : https://prove2.me/theorems/c51f3256-01df-570d-8aa4-35e59d9ed7ef
-- title:
--   Retaining one extra mask coordinate multiplies the output by at most the
-- statement:
--   Retaining one extra mask coordinate multiplies the output by at most the
--   alphabet size in Loewner order. The removed coordinate's zero displacement
--   gives precisely the more-retained state inside the old Kraus average.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskAffinity.lean#L14-L51

import Definitions.hex_aa.hex_6f.Def_CapacityGap_MaskAffinity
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

open Nonadditivity
open Nonadditivity.MaskAffinity
open Channels Entropy MaskAction
open scoped MatrixOrder Matrix ComplexOrder

variable {p m : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]

theorem Nonadditivity.MaskAffinity.adjacent_domination (U : (Fin m → ZMod p) → unitary (Mat d))
    (b : Fin m → Bool) (i : Fin m) (ρ : DensityMatrix d) :
    ((conditionalChannel (Function.update b i true) U).output ρ).matrix ≤
      (p:ℝ) • ((conditionalChannel b U).output ρ).matrix := by sorry
