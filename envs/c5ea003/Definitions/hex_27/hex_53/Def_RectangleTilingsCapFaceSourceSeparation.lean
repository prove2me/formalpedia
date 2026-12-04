-- Prove2me | Definitions.hex_27.hex_53.Def_RectangleTilingsCapFaceSourceSeparation
-- name    : RectangleTilingsCapFaceSourceSeparation
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:57:02.686762+00:00
-- url     : https://prove2.me/theorems/27539d71-c4a5-5d3c-a850-5effe5f5f028
-- title:
--   RectangleTilingsCapFaceSourceSeparation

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
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid

/-! The cyclic extensions of a native cap collar separate differently
oriented outlets using only one late-wide transverse coordinate per face. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.StationaryColumnCollar

theorem facePatch_inner_of_other (outer inner : HalfOpenLatticeBox 3) (selected : Fin 3 → Bool)
    (f : Fin 3 × Bool) (j : Fin 3) (hNormal : j ≠ f.1) (hHelper : j ≠ nextAxis f.1) :
    (facePatch outer inner selected f).lower j = inner.lower j ∧
    (facePatch outer inner selected f).upper j = inner.upper j := by
  simp [facePatch, HalfOpenLatticeBox.axisSlab, annularGridCell, faceCode, annularGridInterval,
    Function.update_of_ne hNormal, Function.update_of_ne hHelper]

private theorem nextAxis_third_of_eq (i j : Fin 3) (h : nextAxis i = j) : nextAxis j ≠ i := by
  subst j
  fin_cases i <;> decide

private theorem nextAxis_of_distinct (i j : Fin 3) (h : i ≠ j) : nextAxis i = j ∨ nextAxis j = i := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide

/-- Only the deeply inset helper side is used here. The other transverse
side can be the original bounded-width physical interval. -/
theorem faceSources_separatedBy_of_orientation {ι : Type} (outer inner : HalfOpenLatticeBox 3)
    (selected : Fin 3 → Bool) (face : ι → Fin 3 × Bool) (source : ι → HalfOpenLatticeBox 3)
    (late : ℤ)
    (hNest : ∀ p, (source p).IsNestedIn (facePatch outer inner selected (face p)))
    (hFar : ∀ p, let j := nextAxis (face p).1
      (source p).upper j + late ≤ inner.lower j ∨ inner.upper j + late ≤ (source p).lower j)
    (hEqualNormal : ∀ p q, p ≠ q → (face p).1 = (face q).1 →
      let j := nextAxis (face p).1
      (source p).upper j + late ≤ (source q).lower j ∨ (source q).upper j + late ≤ (source p).lower j) :
    Pairwise fun p q => (source p).SeparatedBy (source q) late := by
  have ordered (p q : ι) (h : nextAxis (face p).1 = (face q).1) : (source p).SeparatedBy (source q) late := by
    let j := nextAxis (face q).1
    have hj : j ≠ (face p).1 := nextAxis_third_of_eq _ _ h
    have hJ : j ≠ nextAxis (face p).1 := by rw [h]; exact nextAxis_ne _
    obtain ⟨hl, hu⟩ := facePatch_inner_of_other outer inner selected (face p) j hj hJ
    have hBetween := hNest p j
    rw [hl, hu] at hBetween
    refine ⟨j, ?_⟩
    rcases hFar q with hq | hq
    · exact Or.inr (hq.trans hBetween.1)
    · change inner.upper j + late ≤ (source q).lower j at hq
      exact Or.inl (by omega)
  intro p q hn
  by_cases he : (face p).1 = (face q).1
  · exact ⟨nextAxis (face p).1, hEqualNormal p q hn he⟩
  · rcases nextAxis_of_distinct _ _ he with h | h
    · exact ordered p q h
    · obtain ⟨j, hj⟩ := ordered q p h
      exact ⟨j, hj.symm⟩

end ContinuousRectangleTilings.StationaryColumnCollar


