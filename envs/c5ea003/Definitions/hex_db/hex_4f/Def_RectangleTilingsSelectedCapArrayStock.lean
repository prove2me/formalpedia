-- Prove2me | Definitions.hex_db.hex_4f.Def_RectangleTilingsSelectedCapArrayStock
-- name    : RectangleTilingsSelectedCapArrayStock
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:55:16.463781+00:00
-- url     : https://prove2.me/theorems/db4f2dcc-4cbb-5768-9c8d-84f5280c22b6
-- title:
--   RectangleTilingsSelectedCapArrayStock

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-! Select the actual cap atoms in the prescribed shared room before
choosing their outer lattice enclosures. The number and scale of the
literal arrays both precede the late outlet separation. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

def capArraySelectionBound {P : Finset (Box 4)} (M : ℕ+) (movie : Fin 4)
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)) (capCount : ℕ) : ℕ :=
  (exists_uniform_outerCapArrays_diagonal_in_room.{0} M movie hM capCount).choose

structure SelectedCapArrayStock {P : Finset (Box 4)} (M : ℕ+) (movie : Fin 4)
    (scale height gap countBound : ℕ) (room : HalfOpenLatticeBox 3) (core : Finset (Site 3)) where
  count : ℕ
  count_le : count ≤ countBound
  atom : Fin count → Atom P
  boundary : ArrayBoundary P movie scale
  exactAtom : ∀ q : Fin count, ((atom q).tile, (atom q).anchor) ∈ boundary.carriers ∧ boundary.atom ((atom q).tile, (atom q).anchor) = atom q
  exhaust : ∀ p ∈ boundary.carriers, ∃ q, boundary.atom p = atom q
  arrayCount : boundary.carriers.card ≤ countBound
  height_eq : ∀ p ∈ boundary.carriers, boundary.height p = height
  inset : ∀ q j, room.lower j + (gap : ℤ) ≤ (arrayFootprint movie (atom q) scale).lower j ∧
    (arrayFootprint movie (atom q) scale).upper j + (gap : ℤ) ≤ room.upper j
  ordered : ∀ p q : Fin count, p.val < q.val → ∀ j, (arrayFootprint movie (atom p) scale).upper j + (gap : ℤ) ≤
    (arrayFootprint movie (atom q) scale).lower j
  support : (Finset.univ.biUnion fun q => (arrayFootprint movie (atom q) scale).finsetCells) = boundary.footprintSupport
  subset_core : boundary.footprintSupport ⊆ core
  neutral_complement : finiteRegionCharge (periodPalette M) (core \ boundary.footprintSupport) = 0




namespace SelectedCapArrayStock

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {scale height gap countBound : ℕ} {room : HalfOpenLatticeBox 3} {core : Finset (Site 3)}
  (X : SelectedCapArrayStock (P := P) M movie scale height gap countBound room core)







end SelectedCapArrayStock

end ContinuousRectangleTilings.ProjectedArray


