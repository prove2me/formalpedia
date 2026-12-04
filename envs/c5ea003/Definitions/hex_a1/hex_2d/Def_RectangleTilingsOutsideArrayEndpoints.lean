-- Prove2me | Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
-- name    : RectangleTilingsOutsideArrayEndpoints
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:35:23.268833+00:00
-- url     : https://prove2.me/theorems/a12d5a1d-2812-527b-9c02-cac1390d5df4
-- title:
--   RectangleTilingsOutsideArrayEndpoints

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_76.hex_0d.Def_RectangleTilingsThreeStageArrayMovie
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_a5.hex_35.Def_RectangleTilingsParallelArrayTracks
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e8.hex_a0.Def_RectangleTilingsArrayGridPlacement
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_f0.hex_52.Def_RectangleTilingsParallelArrayUpdates

/-! Fixed outside carriers and their exact residue inventories. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)}

def Atom.carrier (a : Atom P) : ArrayCarrier P := (a.tile, a.anchor)

namespace ArrayBoundary

variable {movie : Fin 4} {scale : ℕ}

def residueInventory (M : ℕ+) (A : ArrayBoundary P movie scale) : Multiset (Atom P) :=
  A.carriers.val.map fun p => (A.atom p).heightResidue M







/-- Fixed input carriers occupy row zero and the death-residue column. -/
def InputRoomSlots (M : ℕ+) (A : ArrayBoundary P movie scale)
    (room : HalfOpenLatticeBox 3) (width gap : ℕ) : Prop :=
  ∀ p ∈ A.carriers, ∀ k G,
    (G = arrayGridStrip room 0 width 0 ∨
      G = arrayGridStrip room 1 width (A.height p % (M : ℕ) + 1)) →
    (G : HalfOpenLatticeBox 3).lower k + (gap : ℤ) ≤ (arrayFootprint movie (A.atom p) scale).lower k ∧
      (arrayFootprint movie (A.atom p) scale).upper k + (gap : ℤ) ≤ G.upper k

/-- Fixed output carriers occupy their birth-residue row and column zero. -/
def OutputRoomSlots (M : ℕ+) (A : ArrayBoundary P movie scale)
    (room : HalfOpenLatticeBox 3) (width gap : ℕ) : Prop :=
  ∀ p ∈ A.carriers, ∀ k G,
    (G = arrayGridStrip room 0 width (A.height p % (M : ℕ) + 1) ∨
      G = arrayGridStrip room 1 width 0) →
    (G : HalfOpenLatticeBox 3).lower k + (gap : ℤ) ≤ (arrayFootprint movie (A.atom p) scale).lower k ∧
      (arrayFootprint movie (A.atom p) scale).upper k + (gap : ℤ) ≤ G.upper k

end ArrayBoundary

namespace ArrayTrack



def RoomFits (M : ℕ+) (movie : Fin 4) (scale : ℕ) (room : HalfOpenLatticeBox 3)
    (width gap : ℕ) (t : ArrayTrack P) (a : Atom P) : Prop :=
  ∀ k G,
    (G = arrayGridStrip room 0 width (t.birthRow M).val ∨
      G = arrayGridStrip room 1 width (t.deathColumn M movie).val) →
    (G : HalfOpenLatticeBox 3).lower k + (gap : ℤ) ≤ (arrayFootprint movie a scale).lower k ∧
      (arrayFootprint movie a scale).upper k + (gap : ℤ) ≤ G.upper k

















end ArrayTrack



end ContinuousRectangleTilings.ProjectedArray


