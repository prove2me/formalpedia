-- Prove2me | Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
-- name    : RectangleTilingsNativeLandingRooms
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:38:25.559732+00:00
-- url     : https://prove2.me/theorems/3179a97b-c6dc-5b46-bf65-43a38097e21a
-- title:
--   RectangleTilingsNativeLandingRooms

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Widen the actual native core after its fixed-aperture departure. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton ProjectedRodExterior

/-- A wide receiver is centered on the chosen native core and touches
the same literal far face of the whole native enclosure. -/
def nativeLandingRoom (A : HalfOpenLatticeBox 3) (T wing : ℕ) (p : Site 3)
    (reflected : Bool) (cut : ℤ) : HalfOpenLatticeBox 3 :=
  (⟨fun j => (placedGridCore T p).lower j - (wing : ℤ),
    fun j => (placedGridCore T p).upper j + (wing : ℤ)⟩ : HalfOpenLatticeBox 3).axisSlab 2
    (if reflected then A.lower 2 else cut) (if reflected then cut else A.upper 2)

def nativeBeforeLanding (A : HalfOpenLatticeBox 3) (reflected : Bool) (cut : ℤ) : HalfOpenLatticeBox 3 :=
  A.axisSlab 2 (if reflected then cut else A.lower 2) (if reflected then A.upper 2 else cut)

theorem nativeLandingRoom_tangent_width (A : HalfOpenLatticeBox 3) (T wing : ℕ)
    (p : Site 3) (reflected : Bool) (cut : ℤ) (j : Fin 3) (hj : j ≠ 2) :
    (nativeLandingRoom A T wing p reflected cut).upper j -
      (nativeLandingRoom A T wing p reflected cut).lower j = (T : ℤ) + 2 * (wing : ℤ) := by
  simp [nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore]
  omega

theorem nativeLandingRoom_tangent_period (A : HalfOpenLatticeBox 3) (T wing M : ℕ)
    (p : Site 3) (reflected : Bool) (cut : ℤ) (j : Fin 3) (hj : j ≠ 2)
    (hT : M ∣ T) (hWing : M ∣ wing) :
    (M : ℤ) ∣ (nativeLandingRoom A T wing p reflected cut).upper j -
      (nativeLandingRoom A T wing p reflected cut).lower j := by
  rw [nativeLandingRoom_tangent_width A T wing p reflected cut j hj]
  exact dvd_add (Int.natCast_dvd_natCast.mpr hT) ((Int.natCast_dvd_natCast.mpr hWing).mul_left 2)



theorem nativeLandingRoom_delivery_contact (A : HalfOpenLatticeBox 3) (T wing : ℕ)
    (p : Site 3) (reflected : Bool) (cut : ℤ) :
    let pre := nativeBeforeLanding A reflected cut
    FatRectangularFaceAdjacent (T : ℤ) (nativeDeliveryColumn pre T p reflected)
      (nativeLandingRoom A T wing p reflected cut) := by
  intro pre
  refine ⟨2, ?_, ?_⟩
  · cases reflected <;>
      simp [pre, nativeDeliveryColumn, nativeDeliveryEnd, nativeBeforeLanding,
        nativeLandingRoom, HalfOpenLatticeBox.axisSlab]
  · intro j hj
    have hWing : (0 : ℤ) ≤ wing := Int.natCast_nonneg _
    simp only [nativeDeliveryColumn, nativeLandingRoom, HalfOpenLatticeBox.axisSlab,
      Function.update_of_ne hj]
    rw [min_eq_left (by omega), max_eq_left (by omega)]
    simp [placedGridCore]
    omega







end ContinuousRectangleTilings


