-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_boundedAlignedNativeLandingEnclosure
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:54:44.172624+00:00
-- url     : https://prove2.me/submissions/95d55317-4940-4078-b06d-5e842704908b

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_ff.hex_6c.Def_RectangleTilingsNativeTrackCuts
import Definitions.hex_40.hex_b0.Def_RectangleTilingsCohortPhysicalPlacement

/-! Exceptional local exterior charts with zero, one or two actual native exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings



namespace OpenCornerExteriorMode

































end OpenCornerExteriorMode









































/-- The far enclosure planes are actual mesh planes. A near plane either has a
fat buffer and lies on the mesh, or retains the literal contact with the ambient. -/
theorem exists_alignedOpenCornerEnclosure (a : Site 3) (s : Fin 3 → Bool)
    (A : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (T fat : ℕ) (hT : 0 < T)
    (hLo : ∀ j, openCornerAmbientLo a s A j = 0 ∨
      openCornerAmbientLo a s A j ≤ -(fat : ℤ) - (T : ℤ))
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) + (T : ℤ) ≤ openCornerAmbientHi a s A j) :
    ∃ lo hi : Site 3,
      (openCornerBox a s lo hi).finsetCells ⊆ A.finsetCells ∧
      (∀ j, lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0) ∧
      (∀ j, -(fat : ℤ) - (T : ℤ) ≤ lo j) ∧
      (∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j ∧
          hi j < (openCornerReach f L j : ℤ) + (fat : ℤ) + (T : ℤ)) ∧
      (∀ j, (T : ℤ) ∣ physicalChartCut a s j (hi j)) ∧
      (∀ j, lo j = openCornerAmbientLo a s A j ∨ (T : ℤ) ∣ physicalChartCut a s j (lo j)) := by
  let phase : Site 3 := fun j => if s j then a j else -a j
  let lo : Site 3 := fun j => if openCornerAmbientLo a s A j = 0 then 0 else
    phase j - roundUpMultiple T (phase j + (fat : ℤ))
  let hi : Site 3 := fun j =>
    roundUpMultiple T ((openCornerReach f L j : ℤ) + (fat : ℤ) - phase j) + phase j
  have hDiv (j : Fin 3) (u : ℤ) (hu : (T : ℤ) ∣ u - phase j) :
      (T : ℤ) ∣ physicalChartCut a s j u := by
    cases hs : s j
    · simpa [physicalChartCut, phase, hs, add_comm] using hu
    · simpa [physicalChartCut, phase, hs] using (Int.dvd_neg.mpr hu)
  have hRoundHi (j : Fin 3) := roundUpMultiple_spec hT
    ((openCornerReach f L j : ℤ) + (fat : ℤ) - phase j)
  have hRoundLo (j : Fin 3) := roundUpMultiple_spec hT (phase j + (fat : ℤ))
  have hiSpec (j : Fin 3) :
      (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j ∧
        hi j < (openCornerReach f L j : ℤ) + (fat : ℤ) + (T : ℤ) := by
    obtain ⟨_, h₁, h₂⟩ := hRoundHi j
    dsimp only [hi]
    omega
  have loSpec (j : Fin 3) : -(fat : ℤ) - (T : ℤ) ≤ lo j ∧
      (lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0) ∧ openCornerAmbientLo a s A j ≤ lo j := by
    by_cases h : openCornerAmbientLo a s A j = 0
    · simp only [lo, if_pos h, h, true_or, le_refl, and_true]
      omega
    · have hA := (hLo j).resolve_left h
      obtain ⟨_, h₁, h₂⟩ := hRoundLo j
      simp only [lo, if_neg h]
      omega
  refine ⟨lo, hi, ?_, fun j => (loSpec j).2.1, fun j => (loSpec j).1, hiSpec, ?_, ?_⟩
  · intro x hx
    apply (A.mem_finsetCells_iff x).mpr
    have hh := (mem_openCornerBox a s lo hi x).mp hx
    intro j
    obtain ⟨hxl, hxu⟩ := hh j
    have h₁ := (loSpec j).2.2
    have h₂ := (hiSpec j).2
    have h₃ := hHi j
    cases hs : s j <;>
      simp [openCornerAmbientLo, openCornerAmbientHi, openCornerCoordinate, hs] at h₁ h₃ hxl hxu <;> omega
  · intro j
    apply hDiv
    simpa [hi] using (hRoundHi j).1
  · intro j
    by_cases h : openCornerAmbientLo a s A j = 0
    · exact Or.inl (by simp [lo, h])
    · apply Or.inr
      apply hDiv
      have hEq : lo j - phase j = -roundUpMultiple T (phase j + (fat : ℤ)) := by
        simp [lo, h]
      exact hEq ▸ Int.dvd_neg.mpr (hRoundLo j).1







end ContinuousRectangleTilings

end

/-! Placement and period-neutrality of the actual far receiver. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem nativeFarReceiver_nested_in_reservedBand (A outer : HalfOpenLatticeBox 3)
    (reverse : Bool) (height : ℕ) (hA : A.IsNestedIn outer)
    (hReserve : if reverse then (height : ℤ) ≤ A.lower 2 - outer.lower 2
      else (height : ℤ) ≤ outer.upper 2 - A.upper 2) :
    (nativeFarReceiver A reverse height).IsNestedIn outer := by
  intro j
  by_cases hj : j = 2
  · subst j
    have ha := hA 2
    cases reverse <;> simp [nativeFarReceiver, HalfOpenLatticeBox.axisSlab] at hReserve ⊢ <;> omega
  · simpa [nativeFarReceiver, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hA j







end ContinuousRectangleTilings

end

/-! Reserve an actual chart and its far receiver in one physical guard. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- The local chart's far planes can be rounded to one mesh while
preserving a specified far receiver band inside the physical guard.
On an attached near face the original ambient plane is kept. -/
theorem exists_openCornerReceiverReservation
    (a : Site 3) (s : Fin 3 → Bool) (G : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (mesh fat travel height : ℕ) (hMesh : 0 < mesh) (hFat : 0 < fat)
    (hNear : ∀ j, openCornerAmbientLo a s G j = 0 ∨
      openCornerAmbientLo a s G j ≤ -(fat : ℤ) - (mesh : ℤ))
    (hFar : ∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) + (mesh : ℤ) +
      (if j = 2 then (height : ℤ) else 0) ≤ openCornerAmbientHi a s G j) :
    ∃ lo hi : Site 3,
      let A := openCornerBox a s lo hi
      let B := nativeFarReceiver A (s 2) height
      A.IsNestedIn G ∧ B.IsNestedIn G ∧
      (∀ j, lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0) ∧
      (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) ≤ hi j ∧
        hi j < (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) + (mesh : ℤ)) ∧
      (∀ j, (mesh : ℤ) ∣ physicalChartCut a s j (hi j)) ∧
      (∀ j, lo j = openCornerAmbientLo a s G j ∨ (mesh : ℤ) ∣ physicalChartCut a s j (lo j)) := by
  let L' (j : Fin 3) := L j + travel
  have hReach (j : Fin 3) : (openCornerReach f L' j : ℤ) =
      (openCornerReach f L j : ℤ) + (travel : ℤ) := by
    fin_cases j <;> simp [L', openCornerReach, Nat.cast_add, add_comm, add_left_comm]
  have hRoom (j : Fin 3) : (openCornerReach f L' j : ℤ) + (fat : ℤ) + (mesh : ℤ) ≤
      openCornerAmbientHi a s G j := by
    have h := hFar j
    have hn : (0 : ℤ) ≤ (if j = 2 then (height : ℤ) else 0) := by split <;> simp
    rw [hReach]
    omega
  obtain ⟨lo, hi, hSub, hLo, _, hHi, hAlignHi, hAlignLo⟩ :=
    exists_alignedOpenCornerEnclosure a s G f L' mesh fat hMesh hNear hRoom
  let A := openCornerBox a s lo hi
  have hOpen (j : Fin 3) : lo j < hi j := by
    have h₁ := hLo j
    have h₂ := (hHi j).1
    have h₃ : (0 : ℤ) ≤ openCornerReach f L' j := Int.natCast_nonneg _
    omega
  have hApos (j : Fin 3) : A.lower j < A.upper j := by
    rw [← sub_pos]
    simpa [A, openCornerBox_width] using sub_pos.mpr (hOpen j)
  have hA : A.IsNestedIn G := by
    intro j
    obtain ⟨hl, hu⟩ := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hApos hSub j
    exact ⟨hl, (hApos j).le, hu⟩
  have hReserve : if s 2 then (height : ℤ) ≤ A.lower 2 - G.lower 2
      else (height : ℤ) ≤ G.upper 2 - A.upper 2 := by
    have h₁ := (hHi 2).2
    have h₂ := hFar 2
    rw [hReach] at h₁
    cases hs : s 2 <;>
      simp [A, openCornerBox, openCornerAmbientHi, hs] at h₂ ⊢ <;> omega
  refine ⟨lo, hi, hA, nativeFarReceiver_nested_in_reservedBand A G (s 2) height hA hReserve,
    hLo, ?_, hAlignHi, hAlignLo⟩
  intro j
  simpa only [hReach] using hHi j




end ContinuousRectangleTilings

end

/-! Literal width and phase budgets for widened native delivery rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem exists_nativeMeshCut_inward (a : Site 3) (s : Fin 3 → Bool) (j : Fin 3)
    (T : ℕ) (hT : 0 < T) (lower : ℤ) :
    ∃ z : ℤ, lower ≤ z ∧ z < lower + (T : ℤ) ∧ (T : ℤ) ∣ physicalChartCut a s j z := by
  let phase := if s j then a j else -a j
  obtain ⟨hD, hl, hu⟩ := roundUpMultiple_spec hT (lower - phase)
  let z := roundUpMultiple T (lower - phase) + phase
  refine ⟨z, ?_, ?_, ?_⟩
  · dsimp only [z]
    omega
  · dsimp only [z]
    omega
  · cases hs : s j
    · simpa [z, phase, physicalChartCut, hs] using hD
    · have he : physicalChartCut a s j z = -roundUpMultiple T (lower - phase) := by
        simp [z, phase, physicalChartCut, hs]
      rw [he]
      exact Int.dvd_neg.mpr hD







end ContinuousRectangleTilings

end

/-! Bound the actual inner landing independently of its late outgoing ray. -/
set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings

private theorem exists_bounded_nativeNearPlane
    (a : Site 3) (s : Fin 3 → Bool) (G : HalfOpenLatticeBox 3) (j : Fin 3)
    (mesh fat : ℕ) (hMesh : 0 < mesh)
    (hNear : openCornerAmbientLo a s G j = 0 ∨ openCornerAmbientLo a s G j ≤ -(fat : ℤ) - (mesh : ℤ)) :
    ∃ lo : ℤ, openCornerAmbientLo a s G j ≤ lo ∧ -(fat : ℤ) - (mesh : ℤ) ≤ lo ∧ lo ≤ 0 ∧
      ((lo = 0 ∧ openCornerAmbientLo a s G j = 0) ∨ lo + (fat : ℤ) ≤ 0) ∧
      (lo = openCornerAmbientLo a s G j ∨ (mesh : ℤ) ∣ physicalChartCut a s j lo) := by
  by_cases h : openCornerAmbientLo a s G j = 0
  · have hf := Int.natCast_nonneg fat
    have hm := Int.natCast_nonneg mesh
    exact ⟨0, h.le, by omega, le_rfl, Or.inl ⟨rfl, h⟩, Or.inl h.symm⟩
  · let q : ℤ := if s j then a j else -a j
    let v := roundUpMultiple mesh (q + (fat : ℤ))
    obtain ⟨hD, hL, hU⟩ := roundUpMultiple_spec hMesh (q + (fat : ℤ))
    change (mesh : ℤ) ∣ v at hD
    change q + (fat : ℤ) ≤ v at hL
    change v < q + fat + (mesh : ℤ) at hU
    have hn := hNear.resolve_left h
    have hp := Int.natCast_nonneg fat
    refine ⟨q - v, by omega, by omega, by omega, Or.inr (by omega), Or.inr ?_⟩
    cases hs : s j
    · have he : physicalChartCut a s j (q - v) = -v := by
        simp [q, physicalChartCut, hs]
        omega
      rw [he]
      exact hD.neg_right
    · have he : physicalChartCut a s j (q - v) = v := by simp [q, physicalChartCut, hs]
      rwa [he]

/-- The actual selected inner width is bounded using the local padded
track parameters alone. The outer reserve can then be made as long as
needed for the later private-lead search. -/
theorem exists_boundedAlignedNativeLandingEnclosure_p2mProof_888448786ef8
    (a : Site 3) (s : Fin 3 → Bool) (G : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (T mesh fat extra landingDepth outerDepth : ℕ)
    (hT : 0 < T) (hMesh : 0 < mesh) (hFat : 0 < fat) (hFT : fat ≤ T)
    (hNear : ∀ j, openCornerAmbientLo a s G j = 0 ∨
      openCornerAmbientLo a s G j ≤ -(fat : ℤ) - (mesh : ℤ)) :
    let travel := extra + 4 * T + landingDepth
    (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) + (mesh : ℤ) +
      (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi a s G j) →
    ∃ lo hi : Site 3, ∃ z : ℤ,
      let R := openCornerBox a s lo hi
      let plane := physicalChartCut a s 2 z
      R.IsNestedIn G ∧ (nativeFarReceiver R (s 2) outerDepth).IsNestedIn G ∧
      (∀ j, (lo j = 0 ∧ openCornerAmbientLo a s G j = 0) ∨ lo j + (fat : ℤ) ≤ 0) ∧
      (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) ≤ hi j) ∧
      (∀ j, R.upper j - R.lower j ≤ (openCornerReach f L j : ℤ) + travel + 2 * (fat : ℤ) + 2 * mesh) ∧
      (∀ j, (mesh : ℤ) ∣ physicalChartCut a s j (hi j)) ∧
      (∀ j, lo j = openCornerAmbientLo a s G j ∨ (mesh : ℤ) ∣ physicalChartCut a s j (lo j)) ∧
      (T : ℤ) ∣ plane ∧ nativeMeshWindow hi f L fat 2 z ∧
      (openCornerPaddedReach f L extra 2 : ℤ) + (T : ℤ) + 1 ≤ z ∧
      R.lower 2 < plane ∧ plane < R.upper 2 ∧
      ((landingDepth : ℤ) + (T : ℤ)) ≤ (if s 2 then plane - R.lower 2 else R.upper 2 - plane) := by
  classical
  intro travel hFar
  obtain ⟨old, hi, hOld, hOut, _, hHi, hPhase, _⟩ :=
    exists_openCornerReceiverReservation a s G f L mesh fat travel outerDepth hMesh hFat hNear hFar
  choose lo hLo hLoBounds hLe hExact hLowPhase using fun j =>
    exists_bounded_nativeNearPlane a s G j mesh fat hMesh (hNear j)
  let R := openCornerBox a s lo hi
  have hR : R.IsNestedIn G := by
    intro j
    have ho := hOld j
    have hlo := hLo j
    have hle := hLe j
    have hhi := (hHi j).1
    have ht := Int.natCast_nonneg travel
    have hnr := Int.natCast_nonneg (openCornerReach f L j)
    have hp := Int.natCast_pos.mpr hFat
    cases hs : s j <;> simp [R, openCornerBox, openCornerAmbientLo, hs] at ho hlo ⊢ <;> omega
  have hRcv : (nativeFarReceiver R (s 2) outerDepth).IsNestedIn G := by
    intro j
    by_cases hj : j = 2
    · subst j
      have hh := hOut 2
      cases hs : s 2 <;> simpa [R, nativeFarReceiver, HalfOpenLatticeBox.axisSlab, openCornerBox, hs] using hh
    · simpa only [nativeFarReceiver, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hR j
  have hSpan (j : Fin 3) : R.upper j - R.lower j ≤
      (openCornerReach f L j : ℤ) + travel + 2 * (fat : ℤ) + 2 * mesh := by
    have hl := hLoBounds j
    have hh := (hHi j).2
    rw [show R.upper j - R.lower j = hi j - lo j from openCornerBox_width a s lo hi j]
    omega
  let floor := (openCornerPaddedReach f L extra 2 : ℤ) + 2 * (T : ℤ) + fat
  obtain ⟨z, hz, hTop, hPeriod⟩ := exists_nativeMeshCut_inward a s 2 T hT floor
  have hPadded : (openCornerPaddedReach f L extra 2 : ℤ) = (openCornerReach f L 2 : ℤ) := by
    simp [openCornerPaddedReach]
  have hZ : (openCornerPaddedReach f L extra 2 : ℤ) + (T : ℤ) + 1 ≤ z := by
    have ht := Int.natCast_pos.mpr hT
    have hf := Int.natCast_nonneg fat
    dsimp only [floor] at hz
    omega
  have hRemain : z + (landingDepth : ℤ) + (T : ℤ) ≤ hi 2 := by
    have h := (hHi 2).1
    change (openCornerReach f L 2 : ℤ) + ((extra + 4 * T + landingDepth : ℕ) : ℤ) + (fat : ℤ) ≤ hi 2 at h
    push_cast at h
    dsimp only [floor] at hTop
    have he := Int.natCast_nonneg extra
    omega
  have hWindow : nativeMeshWindow hi f L fat 2 z := by
    right
    have ht := Int.natCast_nonneg T
    have he := Int.natCast_nonneg extra
    have hD := Int.natCast_nonneg landingDepth
    have hFT' := Int.ofNat_le.mpr hFT
    dsimp only [floor] at hz
    exact ⟨by omega, by omega⟩
  have hLZ : lo 2 < z := by
    have hn := Int.natCast_nonneg (openCornerPaddedReach f L extra 2)
    have hl := hLe 2
    have ht := Int.natCast_nonneg T
    omega
  have hZH : z < hi 2 := by
    have ht := Int.natCast_pos.mpr hT
    have hd := Int.natCast_nonneg landingDepth
    omega
  refine ⟨lo, hi, z, hR, hRcv, hExact, fun j => (hHi j).1, hSpan, hPhase, hLowPhase, hPeriod, hWindow, hZ, ?_⟩
  cases hs : s 2 <;> simp [openCornerBox, physicalChartCut, hs] <;> omega

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_boundedAlignedNativeLandingEnclosure_p2mProof_888448786ef8 := @ContinuousRectangleTilings.exists_boundedAlignedNativeLandingEnclosure_p2mProof_888448786ef8
