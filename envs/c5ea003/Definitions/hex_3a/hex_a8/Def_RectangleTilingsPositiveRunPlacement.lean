-- Prove2me | Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
-- name    : RectangleTilingsPositiveRunPlacement
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:12:14.247729+00:00
-- url     : https://prove2.me/theorems/3aa8acc1-28dc-5b9e-a18f-03714251231a
-- title:
--   RectangleTilingsPositiveRunPlacement

import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_ea.hex_9d.Def_RectangleTilingsRequestColoring
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_b9.hex_01.Def_RectangleTilingsFiniteGraphRoutingCatalogue
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition

/-!
# Simultaneous positive run packets at literal shared coarse faces

Finite requests use private blocks of lane slots. Their original normal
intervals are untouched. The room needed for these slots is stated
explicitly and is derived from regulated endpoint separation for actual
adjacent coarse owners.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem LatticeUnitAdjacent.coordinateDist {d : ℕ} {u v : Site d}
    (h : LatticeUnitAdjacent u v) : CoordinateDistLE 1 u v := by
  obtain ⟨i, hi, hrest⟩ := h
  intro k
  by_cases hki : k = i
  · subst k
    rcases hi with hi | hi <;> rw [abs_le] <;> norm_num <;> omega
  · rw [hrest k hki, sub_self, abs_zero]
    exact Nat.cast_nonneg _

theorem ActualCarrierOwnersAdjacent.levels_separated {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {U : Finset (Site d)} {D E : HalfOpenLatticeBox d}
    (h : ActualCarrierOwnersAdjacent F x U D E) (hnear : 1 ≤ nearFactor * F.scale)
    (i : Fin d) (a b : ℤ)
    (ha : (a = D.lower i ∨ a = D.upper i) ∨ (a = E.lower i ∨ a = E.upper i))
    (hb : (b = D.lower i ∨ b = D.upper i) ∨ (b = E.lower i ∨ b = E.upper i))
    (hab : a ≠ b) : (gap : ℤ) < |a - b| := by
  obtain ⟨_, u, _, v, _, huv, huD, hvE⟩ := h
  have huv' := huv.coordinateDist.mono hnear
  rw [← huD, ← hvE] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact F.boxAt_levels_separated x (CoordinateDistLE.refl _ u) ha hb hab
  · exact F.boxAt_levels_separated x huv'.symm ha hb hab
  · exact F.boxAt_levels_separated x huv' ha hb hab
  · exact F.boxAt_levels_separated x (CoordinateDistLE.refl _ v) ha hb hab

/-- Every nonempty tangential overlap of actual adjacent owners has
width greater than the prescribed regulated gap. -/
theorem ActualCarrierOwnersAdjacent.tangent_overlap_gap {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {U : Finset (Site d)} {D E : HalfOpenLatticeBox d}
    (h : ActualCarrierOwnersAdjacent F x U D E) (hnear : 1 ≤ nearFactor * F.scale)
    (i : Fin d) (hoverlap : max (D.lower i) (E.lower i) < min (D.upper i) (E.upper i)) :
    (gap : ℤ) < min (D.upper i) (E.upper i) - max (D.lower i) (E.lower i) := by
  have ha : (max (D.lower i) (E.lower i) = D.lower i ∨ max (D.lower i) (E.lower i) = D.upper i) ∨
      (max (D.lower i) (E.lower i) = E.lower i ∨ max (D.lower i) (E.lower i) = E.upper i) := by
    by_cases hlo : D.lower i ≤ E.lower i
    · exact Or.inr (Or.inl (max_eq_right hlo))
    · exact Or.inl (Or.inl (max_eq_left (le_of_not_ge hlo)))
  have hb : (min (D.upper i) (E.upper i) = D.lower i ∨ min (D.upper i) (E.upper i) = D.upper i) ∨
      (min (D.upper i) (E.upper i) = E.lower i ∨ min (D.upper i) (E.upper i) = E.upper i) := by
    by_cases hhi : D.upper i ≤ E.upper i
    · exact Or.inl (Or.inr (min_eq_left hhi))
    · exact Or.inr (Or.inr (min_eq_right (le_of_not_ge hhi)))
  have hs := h.levels_separated hnear i _ _ ha hb (ne_of_lt hoverlap)
  rw [abs_of_neg (sub_neg.mpr hoverlap)] at hs
  omega

def positiveFacePacketPitch (M a guard : ℕ) : ℕ := a * M + M + guard

def sharedFaceLower {d : ℕ} (D E : HalfOpenLatticeBox d) : Site d :=
  fun i => max (D.lower i) (E.lower i)

def sharedFaceUpper {d : ℕ} (D E : HalfOpenLatticeBox d) : Site d :=
  fun i => min (D.upper i) (E.upper i)





















theorem HalfOpenLatticeBox.disjoint_translate {d : ℕ} {B C : HalfOpenLatticeBox d}
    (h : Disjoint B.cells C.cells) (g : Site d) : Disjoint (B.translate g).cells (C.translate g).cells := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  have he : g + (u - g) = u := by abel
  apply Set.disjoint_left.mp h
  · apply (B.mem_translate_iff g (u - g)).mp
    rw [he]; exact hu
  · apply (C.mem_translate_iff g (u - g)).mp
    rw [he]; exact hv













def faceOwnerCharge {P : Finset (Box 4)} (D E H : HalfOpenLatticeBox 4)
    (c : RectangleChargeRing P) : RectangleChargeRing P := by
  classical
  exact (if H = D then c else 0) + (if H = E then -c else 0)







end ContinuousRectangleTilings


