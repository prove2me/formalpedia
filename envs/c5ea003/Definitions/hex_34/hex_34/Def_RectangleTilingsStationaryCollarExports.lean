-- Prove2me | Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
-- name    : RectangleTilingsStationaryCollarExports
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:53:11.216725+00:00
-- url     : https://prove2.me/theorems/34345ab1-8554-5b3a-b8f7-ddfdaf22d9f3
-- title:
--   RectangleTilingsStationaryCollarExports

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ed.hex_4d.Def_RectangleTilingsTwoAxisBands

/-! Compile stationary physical collars with a private source extension. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_uniform_twoPeriodicBoxTiling_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ (B : HalfOpenLatticeBox 4), (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∃ i j : Fin 4, i ≠ j ∧ ((M : ℕ) : ℤ) ∣ B.upper i - B.lower i ∧
        ((M : ℕ) : ℤ) ∣ B.upper j - B.lower j) → FiniteRegionTiling P B.finsetCells := by
  classical
  have hAxes : ∀ i j : Fin 4, i ≠ j → ∃ p q : Fin 4, p ≠ q ∧
      ∀ k : Fin 4, k ≠ p → k ≠ q → k = i ∨ k = j := by decide
  have hLocal (t : Fin 4 × Fin 4) : ∃ C : ℕ, t.1 ≠ t.2 →
      ∀ B : HalfOpenLatticeBox 4, (C : ℤ) ≤ B.upper t.1 - B.lower t.1 →
      (C : ℤ) ≤ B.upper t.2 - B.lower t.2 → (∀ k, B.lower k ≤ B.upper k) →
      (∀ R ∈ P, ∀ k ≠ t.1, k ≠ t.2 → (R k : ℤ) ∣ B.upper k - B.lower k) → FiniteRegionTiling P B.finsetCells := by
    by_cases ht : t.1 = t.2
    · exact ⟨0, fun hh => (hh ht).elim⟩
    · obtain ⟨C, hC⟩ := hP.exists_twoAxisBandTiling_threshold ht
      exact ⟨C, fun _ => hC⟩
  let bound (t : Fin 4 × Fin 4) := (hLocal t).choose
  refine ⟨Finset.univ.sup bound, fun M hM B hB ⟨i, j, hne, hi, hj⟩ => ?_⟩
  obtain ⟨p, q, hpq, hRest⟩ := hAxes i j hne
  have hb : (bound (p, q) : ℤ) ≤ (Finset.univ.sup bound : ℕ) :=
    Int.ofNat_le.mpr (Finset.le_sup (f := bound) (Finset.mem_univ (p, q)))
  apply (hLocal (p, q)).choose_spec hpq B (hb.trans (hB p)) (hb.trans (hB q))
    (fun k => sub_nonneg.mp ((Int.natCast_nonneg _).trans (hB k)))
  intro R hR k hp hq
  rcases hRest k hp hq with rfl | rfl
  · exact (Int.natCast_dvd_natCast.mpr (hM R hR k)).trans hi
  · exact (Int.natCast_dvd_natCast.mpr (hM R hR k)).trans hj

theorem exists_twoPeriodicBoxTiling_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (B : HalfOpenLatticeBox 4), (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∃ i j : Fin 4, i ≠ j ∧ ((M : ℕ) : ℤ) ∣ B.upper i - B.lower i ∧
        ((M : ℕ) : ℤ) ∣ B.upper j - B.lower j) → FiniteRegionTiling P B.finsetCells := by
  obtain ⟨C, solve⟩ := exists_uniform_twoPeriodicBoxTiling_threshold_four hP
  exact ⟨C, solve M hM⟩

namespace StationaryColumnCollar







end StationaryColumnCollar

open StationaryColumnCollar ProjectedArray



end ContinuousRectangleTilings


