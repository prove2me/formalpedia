-- Prove2me | Theorems.hex_31.hex_94.Thm_Nonadditivity_DeterministicCatalogue_exceptional_site_fraction
-- name    : Nonadditivity.DeterministicCatalogue.exceptional_site_fraction
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:14:55.868582+00:00
-- url     : https://prove2.me/theorems/31943bdf-22b0-555c-9c8d-cf60a3f4b457
-- title:
--   Transfer a conditional catalogue failure frequency to a fraction of physical sites
-- statement:
--   Transfer a conditional catalogue failure frequency to a fraction of physical sites.
--   Even if every padding site fails, its contribution is at most `floor(sqrt(m))/m`.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DeterministicCatalogueCounting.lean#L127-L158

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

theorem Nonadditivity.DeterministicCatalogue.exceptional_site_fraction (H : ℕ) (hp : 3 ≤ p) (hh : 0 < halfWidth p H)
    (P : (RandomForm.UpperPairs (Fin (2*halfWidth p H)) → ZMod p) → Prop) {δ : ℝ}
    (hδ : ((((nonsingular p (2*halfWidth p H)).filter (fun J => ¬P J)).card : ℕ) : ℝ) /
      (nonsingular p (2*halfWidth p H)).card ≤ δ) :
    (((univ.filter (fun i => ¬sitePasses p H P i)).card : ℝ) / (2*H : ℕ)) ≤
      δ + ((2*H).sqrt : ℝ) / (2*H : ℕ) := by sorry
