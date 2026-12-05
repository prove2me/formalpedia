-- Prove2me | Theorems.hex_44.hex_f7.Thm_Nonadditivity_DeterministicCatalogue_exceptional_sites
-- name    : Nonadditivity.DeterministicCatalogue.exceptional_sites
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:12:34.28071+00:00
-- url     : https://prove2.me/theorems/44f7bc0f-b763-58d2-aff0-8274e7a3e37c
-- title:
--   The complement consists exactly of the failing catalogue blocks and the padding pairs
-- statement:
--   The complement consists exactly of the failing catalogue blocks and the padding pairs.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DeterministicCatalogueCounting.lean#L96-L112

import Definitions.hex_39.hex_10.Def_CapacityGap_DeterministicCatalogueCounting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Exact counts in the same finite sets of upper entries as the probability bounds. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue

open Finset
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

theorem Nonadditivity.DeterministicCatalogue.exceptional_sites (H : ℕ)
    (P : (RandomForm.UpperPairs (Fin (2*halfWidth p H)) → ZMod p) → Prop) :
    (univ.filter (fun i => ¬sitePasses p H P i)).card =
      (2*halfWidth p H)*copies p H*((nonsingular p (2*halfWidth p H)).filter (fun J => ¬P J)).card +
      2*paddingPairs p H := by sorry
