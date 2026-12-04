-- Prove2me | Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
-- name    : RectangleTilingsCapInventoryPhases
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:22:22.793245+00:00
-- url     : https://prove2.me/theorems/b5fc83b0-bb75-5be4-8a27-a35e18c2dd9a
-- title:
--   RectangleTilingsCapInventoryPhases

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_5e.hex_fa.Def_RectangleTilingsRightEdgeStageSources
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_d5.hex_28.Def_RectangleTilingsPrefixArrayStages
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Exact residue synchronization for actual cap inventories.  Original
heights may be arbitrarily large and remain individual.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary
variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem PhaseMatched.waitingDual {A B : ArrayBoundary P movie scale} (M : ℕ+)
    (h : A.PhaseMatched M B) : (A.waitingDual M).PhaseMatched M (B.waitingDual M) := by
  refine ⟨h.1, fun p hp => ?_⟩
  have he : A.height p % (M : ℕ) = B.height p % (M : ℕ) := h.2 p hp
  change Nat.ModEq (M : ℕ) ((M : ℕ) - A.height p % (M : ℕ)) ((M : ℕ) - B.height p % (M : ℕ))
  rw [he]

theorem waitingDual_twice_phase (A : ArrayBoundary P movie scale) (M : ℕ+) :
    ((A.waitingDual M).waitingDual M).PhaseMatched M A := by
  refine ⟨rfl, fun p hp => ?_⟩
  change Nat.ModEq (M : ℕ) ((M : ℕ) - ((M : ℕ) - A.height p % (M : ℕ)) % (M : ℕ)) (A.height p)
  by_cases hz : A.height p % (M : ℕ) = 0
  · simp only [hz, Nat.sub_zero, Nat.mod_self]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (M : ℕ))).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hz)).symm
  have hm : (M : ℕ) - A.height p % (M : ℕ) < (M : ℕ) := Nat.sub_lt M.pos (Nat.pos_of_ne_zero hz)
  rw [Nat.mod_eq_of_lt hm, Nat.sub_sub_self (Nat.mod_lt _ M.pos).le]
  exact (A.periodicRepresentative_phase M).2 p hp |>.symm

theorem PhaseMatched.reflect_periodic_to_waitingDual
    {A B : ArrayBoundary P movie scale} {base : Finset (Site 3)} {height : ℕ}
    (M : ℕ+) (h : A.PhaseMatched M B) (hA : A.Fits base height) (hPeriod : (M : ℕ) ∣ height) :
    (A.reflectHeight height).PhaseMatched M (B.waitingDual M) := by
  have hInside : B.footprintSupport ⊆ base := by
    rw [← h.footprintSupport_eq]
    intro x hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    exact (hA p hp).2 hx
  have hRep : (B.periodicRepresentative M).Fits base (M : ℕ) := by
    intro p hp
    refine ⟨(Nat.mod_lt _ M.pos).le, ?_⟩
    exact (Finset.subset_biUnion_of_mem
      (fun q => (arrayFootprint movie (B.atom q) scale).finsetCells) hp).trans hInside
  exact (phaseMatched_trans h (B.periodicRepresentative_phase M)).reflectHeight hA hRep
    ((Nat.modEq_zero_iff_dvd.mpr hPeriod).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm)

end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary


