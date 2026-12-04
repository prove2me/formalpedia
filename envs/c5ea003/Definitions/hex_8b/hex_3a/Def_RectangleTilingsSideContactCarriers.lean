-- Prove2me | Definitions.hex_8b.hex_3a.Def_RectangleTilingsSideContactCarriers
-- name    : RectangleTilingsSideContactCarriers
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:31:23.260943+00:00
-- url     : https://prove2.me/theorems/8b3ab5ac-5e29-5412-9dc9-13dc40dd3faa
-- title:
--   RectangleTilingsSideContactCarriers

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
import Mathlib.Data.Nat.Find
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Definitions.hex_1c.hex_80.Def_RectangleTilingsSidePortPlacement
import Definitions.hex_d5.hex_2a.Def_RectangleTilingsTerminalPackedCarrier
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_1f.hex_72.Def_RectangleTilingsBottomEmission
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Bounded period carriers around literal side, interior, and corner events. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours

/-- Prepare the actual period-divisible macro carrier for every event in
one cluster. All positive boundary gaps and the stationary columns retain
their prescribed clearance. -/
theorem exists_sideContactCarriers {ι : Type} (B : HalfOpenLatticeBox 2) (T : Finset ι)
    (F : ι → HalfOpenLatticeBox 2) (a K C : ℕ) (ha : 0 < a) (hK : 0 < K) (passive : Boundary a)
    (hSide : C ≤ a) (hPass : BottomPortClearance C B passive.anchors (square a))
    (hB : ∀ j, 2 * ((a * K : ℕ) : ℤ) + 2 * (C : ℤ) ≤ B.upper j - B.lower j)
    (hNest : ∀ p ∈ T, (F p).IsNestedIn B)
    (hCount : ∀ p ∈ T, ∀ j, ∃ n : ℕ, n ≤ K ∧ (F p).upper j - (F p).lower j = ((a * n : ℕ) : ℤ))
    (hLo : ∀ p ∈ T, ∀ j, (F p).lower j = B.lower j ∨ (C : ℤ) ≤ (F p).lower j - B.lower j)
    (hHi : ∀ p ∈ T, ∀ j, (F p).upper j = B.upper j ∨ (C : ℤ) ≤ B.upper j - (F p).upper j)
    (hSep : ∀ p ∈ T, ∀ q ∈ T, p ≠ q →
      (F p).SeparatedBy (F q) (6 * (C : ℤ) + 2 * ((a * K : ℕ) : ℤ)))
    (hSparse : ∀ p ∈ T, ∀ x ∈ passive.anchors,
      (F p).SeparatedBy (square a x) (6 * (C : ℤ) + ((a * K : ℕ) : ℤ))) :
    ∃ (origin : ι → Site 2) (lo hi : ι → Fin 2 → ℕ),
      let size : Box 2 := fun _ => ⟨K, hK⟩
      let A (p : ι) := macroGridBox (origin p) a size
      BottomPortClearance C B (T.disjSum passive.anchors) (Sum.elim A (square a)) ∧
      (∀ p ∈ T, ∀ j, lo p j ≤ regularBoxWidth (A p) j / a) ∧
      (∀ p ∈ T, ∀ j, hi p j ≤ regularBoxWidth (A p) j / a) ∧
      (∀ p ∈ T, regularBoxEnclosure (A p) a (lo p) (hi p) = F p) ∧
      (∀ p ∈ T, ∀ j, (A p).upper j - (A p).lower j = ((a * K : ℕ) : ℤ)) ∧
      (∀ p ∈ T, ∀ j, (F p).lower j - (A p).lower j ≤ ((a * K : ℕ) : ℤ) ∧
        (A p).upper j - (F p).upper j ≤ ((a * K : ℕ) : ℤ)) := by
  classical
  have hExists (p : ↥T) :=
    exists_terminalPackedCarrier B (F p.val) a K C ha (hNest p.val p.property)
      (hCount p.val p.property) hB (hLo p.val p.property) (hHi p.val p.property)
  choose packed _hF hPacked hWidth hLeft hRight hReach _hWhole lo hi hLC hHC hCuts using hExists
  let origin (p : ι) := if hp : p ∈ T then (packed ⟨p, hp⟩).lower else (F p).lower
  let lo' (p : ι) := if hp : p ∈ T then lo ⟨p, hp⟩ else fun _ => 0
  let hi' (p : ι) := if hp : p ∈ T then hi ⟨p, hp⟩ else fun _ => 0
  let size : Box 2 := fun _ => ⟨K, hK⟩
  let A (p : ι) := macroGridBox (origin p) a size
  have hEq (p : ι) (hp : p ∈ T) : A p = packed ⟨p, hp⟩ := by
    have he : origin p = (packed ⟨p, hp⟩).lower := dif_pos hp
    apply HalfOpenLatticeBox.ext
    · exact he
    · funext j
      have hw := hWidth ⟨p, hp⟩ j
      change origin p j + ((a * K : ℕ) : ℤ) = (packed ⟨p, hp⟩).upper j
      rw [he]
      omega
  have hPS (p : ι) (hp : p ∈ T) (x : Site 2) (hx : x ∈ passive.anchors) :
      (A p).SeparatedBy (square a x) (6 * (C : ℤ)) := by
    obtain ⟨j, hj | hj⟩ := hSparse p hp x hx
    all_goals
      refine ⟨j, ?_⟩
      rw [hEq p hp]
      have hr := hReach ⟨p, hp⟩ j
      dsimp only at hr
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  refine ⟨origin, lo', hi', ⟨hPass.baseThick, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (p | x) hp
    · have hp' := Finset.inl_mem_disjSum.mp hp
      change (A p).IsNestedIn B
      rw [hEq p hp']
      exact hPacked ⟨p, hp'⟩
    · exact hPass.nested x (Finset.inr_mem_disjSum.mp hp)
  · rintro (p | x) hp j
    · exact (Int.ofNat_le.mpr hSide).trans (macroGrid_thick (origin p) a size j)
    · exact hPass.portThick x (Finset.inr_mem_disjSum.mp hp) j
  · rintro (p | x) hp j
    · have hp' := Finset.inl_mem_disjSum.mp hp
      change (A p).lower j = B.lower j ∨ (C : ℤ) ≤ (A p).lower j - B.lower j
      rw [hEq p hp']
      exact hLeft ⟨p, hp'⟩ j
    · exact hPass.lowerGap x (Finset.inr_mem_disjSum.mp hp) j
  · rintro (p | x) hp j
    · have hp' := Finset.inl_mem_disjSum.mp hp
      change (A p).upper j = B.upper j ∨ (C : ℤ) ≤ B.upper j - (A p).upper j
      rw [hEq p hp']
      exact hRight ⟨p, hp'⟩ j
    · exact hPass.upperGap x (Finset.inr_mem_disjSum.mp hp) j
  · rintro (p | x) hp (q | y) hq hne
    · have hp' := Finset.inl_mem_disjSum.mp hp
      have hq' := Finset.inl_mem_disjSum.mp hq
      obtain ⟨j, hs | hs⟩ := hSep p hp' q hq' (fun h => hne (congrArg Sum.inl h))
      all_goals
        change (A p).SeparatedBy (A q) (6 * (C : ℤ))
        refine ⟨j, ?_⟩
        rw [hEq p hp', hEq q hq']
        have h₁ := hReach ⟨p, hp'⟩ j
        have h₂ := hReach ⟨q, hq'⟩ j
        dsimp only at h₁ h₂
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · exact hPS p (Finset.inl_mem_disjSum.mp hp) y (Finset.inr_mem_disjSum.mp hq)
    · obtain ⟨j, hj⟩ := hPS q (Finset.inl_mem_disjSum.mp hq) x (Finset.inr_mem_disjSum.mp hp)
      exact ⟨j, hj.symm⟩
    · exact hPass.separated x (Finset.inr_mem_disjSum.mp hp) y (Finset.inr_mem_disjSum.mp hq)
        (fun h => hne (congrArg Sum.inr h))
  · intro p hp j
    change lo' p j ≤ regularBoxWidth (A p) j / a
    rw [hEq p hp, show lo' p = lo ⟨p, hp⟩ from dif_pos hp]
    exact hLC ⟨p, hp⟩ j
  · intro p hp j
    change hi' p j ≤ regularBoxWidth (A p) j / a
    rw [hEq p hp, show hi' p = hi ⟨p, hp⟩ from dif_pos hp]
    exact hHC ⟨p, hp⟩ j
  · intro p hp
    change regularBoxEnclosure (A p) a (lo' p) (hi' p) = F p
    rw [hEq p hp, show lo' p = lo ⟨p, hp⟩ from dif_pos hp,
      show hi' p = hi ⟨p, hp⟩ from dif_pos hp]
    exact (hCuts ⟨p, hp⟩).symm
  · intro p hp j
    change (A p).upper j - (A p).lower j = _
    rw [hEq p hp]
    exact hWidth ⟨p, hp⟩ j
  · intro p hp j
    change (F p).lower j - (A p).lower j ≤ _ ∧ (A p).upper j - (F p).upper j ≤ _
    rw [hEq p hp]
    exact hReach ⟨p, hp⟩ j

end ContinuousRectangleTilings


