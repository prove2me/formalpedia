-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_periodicLaneEnclosure
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:38:42.164496+00:00
-- url     : https://prove2.me/submissions/b78d788b-49cf-4b35-bca8-65499bc6d3aa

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
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_32.hex_fa.Thm_ContinuousRectangleTilings_exists_periodic_lookaheadBox

/-! All-period enclosures and positive shells for genuinely one-period lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

open StationaryColumnCollar

/-- Only the two short directions are rounded. The arbitrary original
normal interval is kept literally, and no normal-length bound enters
the enclosure's reach or the ambient room requirement. -/
theorem exists_periodicLaneEnclosure_p2mProof_06e0810c2c93 (ambient physical : HalfOpenLatticeBox 3)
    (normal : Fin 3) (M : ℕ+) (padding margin bound : ℕ) (hBoundPositive : 0 < bound)
    (hPhysical : physical.IsNestedIn ambient)
    (hNormalPeriod : (M : ℤ) ∣ physical.upper normal - physical.lower normal)
    (hBound : ∀ j ≠ normal, physical.upper j - physical.lower j ≤ (bound : ℤ))
    (hRoom : ∀ j ≠ normal, (bound : ℤ) < ambient.upper j - ambient.lower j)
    (hGap : ∀ j ≠ normal,
      (physical.lower j = ambient.lower j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        physical.lower j - ambient.lower j) ∧
      (physical.upper j = ambient.upper j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        ambient.upper j - physical.upper j)) :
    ∃ E : HalfOpenLatticeBox 3, physical.IsNestedIn E ∧ E.IsNestedIn ambient ∧
      E.lower normal = physical.lower normal ∧ E.upper normal = physical.upper normal ∧
      (∀ j, (M : ℤ) ∣ E.upper j - E.lower j) ∧
      (∀ j ≠ normal, E.upper j - E.lower j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ)) ∧
      (∀ j, (physical.lower j - E.lower j = 0 ∨ (padding : ℤ) ≤ physical.lower j - E.lower j) ∧
        (E.upper j - physical.upper j = 0 ∨ (padding : ℤ) ≤ E.upper j - physical.upper j)) ∧
      (∀ j, physical.lower j - E.lower j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ) ∧
        E.upper j - physical.upper j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ)) ∧
      (∀ j ≠ normal,
        (E.lower j = ambient.lower j ∨ (margin : ℤ) ≤ E.lower j - ambient.lower j) ∧
        (E.upper j = ambient.upper j ∨ (margin : ℤ) ≤ ambient.upper j - E.upper j)) := by
  let reach : ℤ := (padding : ℤ) + (M : ℤ) + (margin : ℤ) + (bound : ℤ) + 1
  let proxyAmbient := ambient.axisSlab normal (-reach) (1 + reach)
  let proxyPhysical := physical.axisSlab normal 0 1
  have hASame (j : Fin 3) (hj : j ≠ normal) :
      proxyAmbient.lower j = ambient.lower j ∧ proxyAmbient.upper j = ambient.upper j := by
    simp only [proxyAmbient, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hFSame (j : Fin 3) (hj : j ≠ normal) :
      proxyPhysical.lower j = physical.lower j ∧ proxyPhysical.upper j = physical.upper j := by
    simp only [proxyPhysical, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hProxy : proxyPhysical.IsNestedIn proxyAmbient := by
    intro j
    by_cases hj : j = normal
    · subst j
      simp only [proxyAmbient, proxyPhysical, HalfOpenLatticeBox.axisSlab, Function.update_self]
      dsimp only [reach]
      constructor
      · omega
      · constructor <;> omega
    · rw [(hASame j hj).1, (hASame j hj).2, (hFSame j hj).1, (hFSame j hj).2]
      exact hPhysical j
  have hProxyBound (j : Fin 3) : proxyPhysical.upper j - proxyPhysical.lower j ≤ (bound : ℤ) := by
    by_cases hj : j = normal
    · subst j
      simp only [proxyPhysical, HalfOpenLatticeBox.axisSlab, Function.update_self, sub_zero]
      exact_mod_cast hBoundPositive
    · rw [(hFSame j hj).1, (hFSame j hj).2]
      exact hBound j hj
  have hProxyRoom (j : Fin 3) : (bound : ℤ) < proxyAmbient.upper j - proxyAmbient.lower j := by
    by_cases hj : j = normal
    · subst j
      simp only [proxyAmbient, HalfOpenLatticeBox.axisSlab, Function.update_self]
      dsimp only [reach]
      omega
    · rw [(hASame j hj).1, (hASame j hj).2]
      exact hRoom j hj
  have hProxyGap (j : Fin 3) :
      (proxyPhysical.lower j = proxyAmbient.lower j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        proxyPhysical.lower j - proxyAmbient.lower j) ∧
      (proxyPhysical.upper j = proxyAmbient.upper j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        proxyAmbient.upper j - proxyPhysical.upper j) := by
    by_cases hj : j = normal
    · subst j
      simp only [proxyAmbient, proxyPhysical, HalfOpenLatticeBox.axisSlab, Function.update_self]
      dsimp only [reach]
      push_cast
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
    · rw [(hASame j hj).1, (hASame j hj).2, (hFSame j hj).1, (hFSame j hj).2]
      exact hGap j hj
  obtain ⟨E₀, hCollar, hE₀, hPer, hWidth, hWall⟩ := exists_periodic_lookaheadBox
    proxyAmbient proxyPhysical M padding margin bound hProxy hProxyBound hProxyRoom hProxyGap
  have hBuffer (j : Fin 3) :
      (proxyPhysical.lower j - E₀.lower j = 0 ∨ (padding : ℤ) ≤ proxyPhysical.lower j - E₀.lower j) ∧
      (E₀.upper j - proxyPhysical.upper j = 0 ∨ (padding : ℤ) ≤ E₀.upper j - proxyPhysical.upper j) := by
    constructor
    · rcases (hWall j).1 with ⟨he, hf⟩ | ⟨hn, _⟩
      · exact Or.inl (by omega)
      · have hh := (hCollar j).1
        have hc : E₀.lower j ≤ proxyPhysical.lower j - (padding : ℤ) := by
          simpa only [ambientColumnCollar, if_neg hn] using hh
        exact Or.inr (by omega)
    · rcases (hWall j).2 with ⟨he, hf⟩ | ⟨hn, _⟩
      · exact Or.inl (by omega)
      · have hh := (hCollar j).2.2
        have hc : proxyPhysical.upper j + (padding : ℤ) ≤ E₀.upper j := by
          simpa only [ambientColumnCollar, if_neg hn] using hh
        exact Or.inr (by omega)
  let E := E₀.axisSlab normal (physical.lower normal) (physical.upper normal)
  have hSame (j : Fin 3) (hj : j ≠ normal) : E.lower j = E₀.lower j ∧ E.upper j = E₀.upper j := by
    simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hExact : E.lower normal = physical.lower normal ∧ E.upper normal = physical.upper normal := by
    simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_self, and_self]
  have hInner : physical.IsNestedIn E := by
    intro j
    by_cases hj : j = normal
    · subst j
      rw [hExact.1, hExact.2]
      exact ⟨le_rfl, (hPhysical normal).2.1, le_rfl⟩
    · have hb := hBuffer j
      rw [(hFSame j hj).1, (hFSame j hj).2] at hb
      rw [(hSame j hj).1, (hSame j hj).2]
      exact ⟨by omega, (hPhysical j).2.1, by omega⟩
  refine ⟨E, hInner, ?_, hExact.1, hExact.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = normal
    · subst j
      rw [hExact.1, hExact.2]
      exact hPhysical normal
    · rw [(hSame j hj).1, (hSame j hj).2, ← (hASame j hj).1, ← (hASame j hj).2]
      exact hE₀ j
  · intro j
    by_cases hj : j = normal
    · subst j
      rw [hExact.1, hExact.2]
      exact hNormalPeriod
    · rw [(hSame j hj).1, (hSame j hj).2]
      exact hPer j
  · intro j hj
    rw [(hSame j hj).1, (hSame j hj).2]
    exact hWidth j
  · intro j
    by_cases hj : j = normal
    · subst j
      simp only [hExact.1, hExact.2, sub_self, true_or, and_self]
    · rw [(hSame j hj).1, (hSame j hj).2, ← (hFSame j hj).1, ← (hFSame j hj).2]
      exact hBuffer j
  · intro j
    by_cases hj : j = normal
    · subst j
      simp only [hExact.1, hExact.2, sub_self]
      exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩
    · have hn := hInner j
      have hw := hWidth j
      rw [← (hSame j hj).1, ← (hSame j hj).2] at hw
      constructor <;> omega
  · intro j hj
    have hw := hWall j
    rw [(hASame j hj).1, (hASame j hj).2] at hw
    rw [(hSame j hj).1, (hSame j hj).2]
    exact ⟨hw.1.imp And.left And.right, hw.2.imp And.left And.right⟩



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_periodicLaneEnclosure_p2mProof_06e0810c2c93 := @ContinuousRectangleTilings.exists_periodicLaneEnclosure_p2mProof_06e0810c2c93
