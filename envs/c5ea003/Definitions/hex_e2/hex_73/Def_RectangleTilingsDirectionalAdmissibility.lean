-- Prove2me | Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
-- name    : RectangleTilingsDirectionalAdmissibility
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:00:31.798179+00:00
-- url     : https://prove2.me/theorems/e27375db-9f97-52a1-a3bd-730f24cbb76b
-- title:
--   RectangleTilingsDirectionalAdmissibility

import Mathlib.Data.Finset.Max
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
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Weaken geometric thresholds and reflect literal directional holes. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.axisReflection_involutive {d : ℕ} (axis : Fin d) (c : ℤ) :
    Function.Involutive (fun B : HalfOpenLatticeBox d => B.reflect axis c) := by
  intro B
  apply HalfOpenLatticeBox.ext <;> funext j <;> by_cases h : j = axis
  all_goals first | subst j; simp [HalfOpenLatticeBox.reflect] | simp [HalfOpenLatticeBox.reflect, Function.update_of_ne h]

theorem HalfOpenLatticeBox.reflect_width_eq {d : ℕ} (B : HalfOpenLatticeBox d) (axis : Fin d) (c : ℤ) (j : Fin d) :
    (B.reflect axis c).upper j - (B.reflect axis c).lower j = B.upper j - B.lower j := by
  by_cases h : j = axis
  · subst j
    simp only [HalfOpenLatticeBox.reflect, Function.update_self]
    omega
  · simp only [HalfOpenLatticeBox.reflect, Function.update_of_ne h]

theorem HalfOpenLatticeBox.IsNestedIn.axisReflect {d : ℕ} {A B : HalfOpenLatticeBox d}
    (h : A.IsNestedIn B) (axis : Fin d) (c : ℤ) :
    (A.reflect axis c).IsNestedIn (B.reflect axis c) := by
  intro j
  have hw := h j
  by_cases he : j = axis
  · subst j
    simp only [HalfOpenLatticeBox.reflect, Function.update_self]
    omega
  · simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne he] using hw



/-- Lowering the minimum and separation thresholds, or increasing the
bounded side catalogue, keeps the same physical box admissible. -/
theorem DirectionalHoleAdmissible.weaken {A B : HalfOpenLatticeBox 4} {movie : Fin 4}
    {M g₀ bound G g₁ bound₁ G₁ : ℕ} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible A B movie M g₀ bound G kind)
    (hMin : g₁ ≤ g₀) (hBound : bound ≤ bound₁) (hGap : G₁ ≤ G) :
    DirectionalHoleAdmissible A B movie M g₁ bound₁ G₁ kind := by
  refine ⟨h.nested, fun j => (Int.ofNat_le.mpr hMin).trans (h.minimum_width j), ?_, ?_⟩
  · have hb : (bound : ℤ) ≤ (bound₁ : ℤ) := Int.ofNat_le.mpr hBound
    cases kind with
    | bounded => exact fun j => (h.side_condition j).trans hb
    | movieLong => exact fun j hj => (h.side_condition j hj).trans hb
    | baseRun => exact ⟨h.side_condition.1, fun j hj => (h.side_condition.2 j hj).trans hb⟩
  · intro j
    have hm : kind.requiredGap g₁ G₁ j ≤ kind.requiredGap g₀ G j := by
      simp only [DirectionalHoleKind.requiredGap.eq_def]
      split
      · exact hMin
      · cases kind with
        | bounded => exact hGap
        | movieLong => exact hGap
        | baseRun normal _ =>
          change (if j = normal then g₁ else G₁) ≤ (if j = normal then g₀ else G)
          split_ifs <;> assumption
    exact ⟨(h.boundary_gaps j).1.imp id (fun hh => (Int.ofNat_le.mpr hm).trans hh),
      (h.boundary_gaps j).2.imp id (fun hh => (Int.ofNat_le.mpr hm).trans hh)⟩

end ContinuousRectangleTilings


