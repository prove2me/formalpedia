-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_networkPrefixUpperResidueWindow
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:56:09.797481+00:00
-- url     : https://prove2.me/submissions/05ccb417-00fc-4af8-9a68-ffa167261335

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# Positive pieces of the network prefix converter

The network and room cells use two periodic base sides. The exterior
uses a positive projected tiling through the whole periodic height.
All overlays preserve the literal prefix, tail, and export sets.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings















/-- Choose a bounded residue window at the upper transport face. Its
other lower faces have the prescribed period-correct offsets, and
all positive shell margins are period divisible. -/
theorem exists_networkPrefixUpperResidueWindow_p2mProof_29c1fa07e1a0 (M : ℕ+) (C : ℕ) (transport : Fin 3)
    (D : HalfOpenLatticeBox 3) (gap : Fin 3 → ℤ)
    (hTop : 2 * (C : ℤ) + (M : ℤ) ≤ D.upper transport - D.lower transport)
    (hGap : ∀ j ≠ transport, (C : ℤ) ≤ gap j ∧ (M : ℤ) ∣ gap j ∧
      gap j + 2 * (C : ℤ) + (M : ℤ) ≤ D.upper j - D.lower j) :
    ∃ Q : HalfOpenLatticeBox 3, Q.IsNestedIn D ∧ Q.upper transport = D.upper transport ∧
      (∀ j, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
      (∀ j, (C : ℤ) ≤ Q.lower j - D.lower j ∧ (M : ℤ) ∣ Q.lower j - D.lower j) ∧
      (∀ j ≠ transport, Q.lower j - D.lower j = gap j ∧
        (C : ℤ) ≤ D.upper j - Q.upper j ∧ (M : ℤ) ∣ D.upper j - Q.upper j) := by
  let len (j : Fin 3) := D.upper j - D.lower j
  let w (j : Fin 3) := (C : ℤ) + (len j - C) % (M : ℤ)
  let left (j : Fin 3) := if j = transport then len j - w j else gap j
  let Q : HalfOpenLatticeBox 3 := ⟨fun j => D.lower j + left j, fun j => D.lower j + left j + w j⟩
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  have hW (j : Fin 3) : (C : ℤ) ≤ w j ∧ w j < (C : ℤ) + (M : ℤ) := by
    have hlo := Int.emod_nonneg (len j - C) hM.ne'
    have hhi := Int.emod_lt_of_pos (len j - C) hM
    dsimp only [w]
    omega
  have hRest (j : Fin 3) : (M : ℤ) ∣ len j - w j := by
    refine ⟨(len j - C) / (M : ℤ), ?_⟩
    have h := Int.emod_add_mul_ediv (len j - C) (M : ℤ)
    dsimp only [w]
    omega
  have hWidth (j : Fin 3) : Q.upper j - Q.lower j = w j := by
    change (D.lower j + left j) + w j - (D.lower j + left j) = w j
    omega
  have hLeft (j : Fin 3) : Q.lower j - D.lower j = left j := by
    change D.lower j + left j - D.lower j = left j
    omega
  have hRight (j : Fin 3) : D.upper j - Q.upper j = len j - w j - left j := by
    change D.upper j - (D.lower j + left j + w j) = (D.upper j - D.lower j) - w j - left j
    omega
  have hL (j : Fin 3) : (C : ℤ) ≤ left j ∧ (M : ℤ) ∣ left j := by
    by_cases hj : j = transport
    · subst j
      simp only [left, if_pos rfl]
      have hTop' : 2 * (C : ℤ) + (M : ℤ) ≤ len transport := hTop
      exact ⟨by have := (hW transport).2; omega, hRest transport⟩
    · exact ⟨by simpa only [left, if_neg hj] using (hGap j hj).1,
        by simpa only [left, if_neg hj] using (hGap j hj).2.1⟩
  have hR (j : Fin 3) (hj : j ≠ transport) :
      (C : ℤ) ≤ len j - w j - left j ∧ (M : ℤ) ∣ len j - w j - left j := by
    have hFit : gap j + 2 * (C : ℤ) + (M : ℤ) ≤ len j := (hGap j hj).2.2
    have hw := (hW j).2
    simp only [left, if_neg hj]
    exact ⟨by omega, dvd_sub (hRest j) (hGap j hj).2.1⟩
  have hEnd : Q.upper transport = D.upper transport := by
    have h := hRight transport
    simp only [left, if_pos rfl, sub_self] at h
    exact (sub_eq_zero.mp h).symm
  refine ⟨Q, ?_, hEnd, ?_, ?_, ?_⟩
  · intro j
    have hl := hLeft j
    have hw := hWidth j
    have hnon : (0 : ℤ) ≤ C := Int.natCast_nonneg _
    have hl' := (hL j).1
    have hw' := (hW j).1
    refine ⟨by omega, by omega, ?_⟩
    by_cases he : j = transport
    · subst j
      exact hEnd.le
    · have hr := hRight j
      have hr' := (hR j he).1
      omega
  · intro j
    rw [hWidth]
    exact hW j
  · intro j
    rw [hLeft]
    exact hL j
  · intro j hj
    rw [hLeft, hRight]
    exact ⟨if_neg hj, hR j hj⟩









end ContinuousRectangleTilings

theorem solution : type_of% @ContinuousRectangleTilings.exists_networkPrefixUpperResidueWindow_p2mProof_29c1fa07e1a0 := @ContinuousRectangleTilings.exists_networkPrefixUpperResidueWindow_p2mProof_29c1fa07e1a0
