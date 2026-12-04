-- Prove2me | Definitions.hex_07.hex_ca.Def_RectangleTilingsStrongIrreducibility
-- name    : RectangleTilingsStrongIrreducibility
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:04:49.959896+00:00
-- url     : https://prove2.me/theorems/07ca80be-1daa-580e-bfe5-5138431f5a7f
-- title:
--   RectangleTilingsStrongIrreducibility

import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Strong irreducibility under finite-window maps

Two desired output patterns lift to input patterns on the corresponding
supports expanded by the window. Enlarging the forbidden displacement set
ensures that these expanded supports can still be amalgamated.

The proper-coloring example extends partial colorings by greedy recursion
and uses this extension to amalgamate two separated proper patterns.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- The supports are separated when their pairwise displacements avoid `gap`. -/
def DisplacementSeparated {d : ℕ} (gap U V : Finset (Site d)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, u - v ∉ gap

/-- Strong irreducibility means that any two patterns on separated finite
supports can be realized together by a point of `X`, for some fixed finite gap. -/
def StronglyIrreducible {d : ℕ} {A : Type*} (X : Set (Site d → A)) : Prop :=
  ∃ gap : Finset (Site d), ∀ (U V : Finset (Site d)), DisplacementSeparated gap U V →
    ∀ x ∈ X, ∀ y ∈ X, ∃ z ∈ X,
      Set.EqOn z x (U : Set (Site d)) ∧ Set.EqOn z y (V : Set (Site d))

/-- At site `u`, the output on `X` depends only on the input at `u + w`
for offsets `w` in the same fixed finite window. -/
def HasBlockWindowOn {d : ℕ} {A B : Type*} (f : (Site d → A) → (Site d → B))
    (X : Set (Site d → A)) (window : Finset (Site d)) : Prop :=
  ∀ (u : Site d), ∀ x ∈ X, ∀ y ∈ X,
    (∀ w ∈ window, x (u + w) = y (u + w)) → f x u = f y u



/-- A coloring is proper on `S` when adjacent sites of `S` have distinct colors. -/
def IsProperDisplacementColoringOn {V A : Type*} [Sub V] (neighbors : Finset V)
    (S : Set V) (x : V → A) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u - v ∈ neighbors → x u ≠ x v

/-- The proper colorings for a finite set of allowed neighbor displacements. -/
def properDisplacementColorings {V : Type*} [Sub V] (neighbors : Finset V) (m : ℕ) :
    Set (V → Fin m) :=
  {x | IsProperDisplacementColoringOn neighbors Set.univ x}











end ContinuousRectangleTilings


