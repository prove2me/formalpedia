-- Prove2me | Definitions.hex_28.hex_89.Def_RectangleTilingsActualRunStationaryGeometry
-- name    : RectangleTilingsActualRunStationaryGeometry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:54:04.945172+00:00
-- url     : https://prove2.me/theorems/28895897-7602-5fcd-a308-f71f296b7b16
-- title:
--   RectangleTilingsActualRunStationaryGeometry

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_86.hex_5d.Def_RectangleTilingsWallPhaseStationaryEnclosure
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! The selected oriented run provides all hypotheses of the wall-phase collar. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledRunFootprint

variable {A raw : HalfOpenLatticeBox 4} {movie normal : Fin 4}
  {M bottom top expansion : ℕ} {band : EventInterval}
  (W : ScheduledRunFootprint A raw movie normal M bottom top expansion band)

/-- The literal new reserve stays attached when the source touches a wall.
Otherwise a bounded expansion only consumes the specified late reserve.
The long direction is exactly the original one. -/
theorem projected_stationary_geometry (own : Fin 3) (hOwn : movie.succAbove own = normal)
    (minimum bound clearance mesh threshold : ℕ)
    (hMinimum : threshold ≤ minimum) (hClear : max threshold (4 * mesh) + expansion ≤ clearance)
    (hRaw : DirectionalHoleAdmissible A raw movie M minimum bound clearance
      (.baseRun normal (hOwn ▸ Fin.succAbove_ne _ _))) :
    let B := projectedLatticeBox A movie
    let E := projectedLatticeBox W.reserve movie
    E.IsNestedIn B ∧
      (∀ j, (threshold : ℤ) ≤ E.upper j - E.lower j) ∧
      (∀ j, E.lower j = B.lower j ∨ (threshold : ℤ) ≤ E.lower j - B.lower j) ∧
      (∀ j, E.upper j = B.upper j ∨ (threshold : ℤ) ≤ B.upper j - E.upper j) ∧
      (∀ j ≠ own, E.upper j - E.lower j ≤ (expansion : ℤ)) ∧
      (∀ j ≠ own, E.lower j = B.lower j ∨ 4 * (mesh : ℤ) ≤ E.lower j - B.lower j) ∧
      (∀ j ≠ own, E.upper j = B.upper j ∨ 4 * (mesh : ℤ) ≤ B.upper j - E.upper j) := by
  intro B E
  have hT : (threshold : ℤ) ≤ minimum := Int.ofNat_le.mpr hMinimum
  have hC : ((max threshold (4 * mesh) : ℕ) : ℤ) + expansion ≤ clearance := by exact_mod_cast hClear
  have hCT : (threshold : ℤ) ≤ ((max threshold (4 * mesh) : ℕ) : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
  have hCM : 4 * (mesh : ℤ) ≤ ((max threshold (4 * mesh) : ℕ) : ℤ) := by
    exact_mod_cast (le_max_right threshold (4 * mesh))
  have hN (j : Fin 3) : E.lower j = B.lower j ∨ (threshold : ℤ) ≤ E.lower j - B.lower j := by
    have hb := hRaw.boundary_gaps (movie.succAbove j)
    have hr := W.geometry.contains_hole (movie.succAbove j)
    have hn := W.geometry.in_ambient (movie.succAbove j)
    have he := W.geometry.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)
    change W.reserve.lower (movie.succAbove j) = A.lower (movie.succAbove j) ∨
      (threshold : ℤ) ≤ W.reserve.lower (movie.succAbove j) - A.lower (movie.succAbove j)
    by_cases hj : j = own
    · subst j
      rw [hOwn, W.geometry.normal_exact.1]
      simp only [DirectionalHoleKind.requiredGap, hOwn, if_true, ite_self] at hb
      exact hb.1.imp id (hT.trans ·)
    · have hd : movie.succAbove j ≠ normal := fun h => hj (Fin.succAbove_right_injective (h.trans hOwn.symm))
      simp only [DirectionalHoleKind.requiredGap, Fin.succAbove_ne, hd, if_false] at hb
      rcases hb.1 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  have hU (j : Fin 3) : E.upper j = B.upper j ∨ (threshold : ℤ) ≤ B.upper j - E.upper j := by
    have hb := hRaw.boundary_gaps (movie.succAbove j)
    have hr := W.geometry.contains_hole (movie.succAbove j)
    have hn := W.geometry.in_ambient (movie.succAbove j)
    have he := W.geometry.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)
    change W.reserve.upper (movie.succAbove j) = A.upper (movie.succAbove j) ∨
      (threshold : ℤ) ≤ A.upper (movie.succAbove j) - W.reserve.upper (movie.succAbove j)
    by_cases hj : j = own
    · subst j
      rw [hOwn, W.geometry.normal_exact.2]
      simp only [DirectionalHoleKind.requiredGap, hOwn, if_true, ite_self] at hb
      exact hb.2.imp id (hT.trans ·)
    · have hd : movie.succAbove j ≠ normal := fun h => hj (Fin.succAbove_right_injective (h.trans hOwn.symm))
      simp only [DirectionalHoleKind.requiredGap, Fin.succAbove_ne, hd, if_false] at hb
      rcases hb.2 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  refine ⟨fun j => W.geometry.in_ambient (movie.succAbove j), ?_, hN, hU, ?_, ?_, ?_⟩
  · intro j
    have h := hRaw.minimum_width (movie.succAbove j)
    have hn := W.geometry.contains_hole (movie.succAbove j)
    change (threshold : ℤ) ≤ W.reserve.upper (movie.succAbove j) - W.reserve.lower (movie.succAbove j)
    omega
  · intro j hj
    have hd : movie.succAbove j ≠ normal := fun h => hj (Fin.succAbove_right_injective (h.trans hOwn.symm))
    exact W.geometry.transverse_width _ (Fin.succAbove_ne _ _) hd
  · intro j hj
    have hd : movie.succAbove j ≠ normal := fun h => hj (Fin.succAbove_right_injective (h.trans hOwn.symm))
    have hb := hRaw.boundary_gaps (movie.succAbove j)
    have hr := W.geometry.contains_hole (movie.succAbove j)
    have hn := W.geometry.in_ambient (movie.succAbove j)
    have he := W.geometry.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)
    simp only [DirectionalHoleKind.requiredGap, Fin.succAbove_ne, hd, if_false] at hb
    change W.reserve.lower (movie.succAbove j) = A.lower (movie.succAbove j) ∨
      4 * (mesh : ℤ) ≤ W.reserve.lower (movie.succAbove j) - A.lower (movie.succAbove j)
    rcases hb.1 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · intro j hj
    have hd : movie.succAbove j ≠ normal := fun h => hj (Fin.succAbove_right_injective (h.trans hOwn.symm))
    have hb := hRaw.boundary_gaps (movie.succAbove j)
    have hr := W.geometry.contains_hole (movie.succAbove j)
    have hn := W.geometry.in_ambient (movie.succAbove j)
    have he := W.geometry.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)
    simp only [DirectionalHoleKind.requiredGap, Fin.succAbove_ne, hd, if_false] at hb
    change W.reserve.upper (movie.succAbove j) = A.upper (movie.succAbove j) ∨
      4 * (mesh : ℤ) ≤ A.upper (movie.succAbove j) - W.reserve.upper (movie.succAbove j)
    rcases hb.2 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end ContinuousRectangleTilings.ScheduledRunFootprint


