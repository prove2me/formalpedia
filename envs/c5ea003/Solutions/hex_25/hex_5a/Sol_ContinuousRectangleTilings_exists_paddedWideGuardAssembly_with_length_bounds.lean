-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_paddedWideGuardAssembly_with_length_bounds
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:04:47.231987+00:00
-- url     : https://prove2.me/submissions/90a6b867-6e1f-462d-99fa-92fd8a4017ee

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Theorems.hex_f2.hex_18.Thm_ContinuousRectangleTilings_exists_paddedWideNativeLandingFamily
import Theorems.hex_36.hex_db.Thm_ContinuousRectangleTilings_exists_inwardNativeGuard

/-!
# Open-corner absorption arenas

The two actual terminals of a hole use disjoint open arms. The
orientation can change independently on each base coordinate, allowing
literal contact at mixed upper and lower outer faces.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

















namespace OpenCornerArenas















end OpenCornerArenas















/-- Enlarge each original width by a prescribed margin and round the
new length upward to the original period. -/
theorem exists_openCorner_periodicLengths (M : ℕ+) (f : Fin 3 → ℕ) (margin : ℕ) :
    ∃ L : Fin 3 → ℕ, ∀ j, (M : ℕ) ∣ L j ∧ f j + margin ≤ L j ∧ L j < f j + margin + M := by
  let L (j : Fin 3) := (roundUpMultiple M ((f j + margin : ℕ) : ℤ)).toNat
  refine ⟨L, fun j => ?_⟩
  obtain ⟨hD, hLo, hHi⟩ := roundUpMultiple_spec M.pos ((f j + margin : ℕ) : ℤ)
  have hc : (L j : ℤ) = roundUpMultiple M ((f j + margin : ℕ) : ℤ) :=
    Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans hLo)
  refine ⟨Int.natCast_dvd_natCast.mp (hc.symm ▸ hD), Int.ofNat_le.mp ?_, Int.ofNat_lt.mp ?_⟩
  · rwa [hc]
  · rwa [hc, Nat.cast_add]







































end ContinuousRectangleTilings

end

/-! Private terminal columns for bounded vertically stacked F/G neighborhoods. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton
open ProjectedArray



theorem blockedCohortMeshLabels_card_le {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (T width : ℕ) (axis : Fin 3) (hWidth : ∀ t ∈ S, (B t).upper axis - (B t).lower axis ≤ (width : ℤ)) :
    (blockedCohortMeshLabels S B T axis).card ≤ S.card * width := by
  calc
    _ ≤ ∑ t ∈ S, ((Finset.Ico ((B t).lower axis) ((B t).upper axis)).image (· / gridPitch T)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ S, width := by
      apply Finset.sum_le_sum
      intro t ht
      refine Finset.card_image_le.trans ?_
      rw [Int.card_Ico]
      exact Int.toNat_le.mpr (hWidth t ht)
    _ = _ := by simp







namespace PrivateCohortComb

variable {n : ℕ} (W : PrivateCohortComb n)



end PrivateCohortComb









namespace StackedPhysicalExit

variable {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {reverse : Fin 3 → Bool} {axis : Fin 3}



















end StackedPhysicalExit











end ContinuousRectangleTilings

end

/-! Widen a fixed-aperture native exit onto an exact late regular mesh. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton







theorem wideNativeGridScale_ge (T enlargement : ℕ) : T ≤ wideNativeGridScale T enlargement := by
  simpa [wideNativeGridScale] using Nat.mul_le_mul_right T (Nat.le_add_left 1 (8 * enlargement))















end ContinuousRectangleTilings

end

/-! Exact ambient wall readback for the padded native guard. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

/-- The prescribed near-side allowance is clipped exactly at an original
ambient wall. This keeps the exceptional endpoint in the common coarse
atlas when the literal original wall is off phase. -/
theorem exists_exactInwardNativeGuard (ambient F : HalfOpenLatticeBox 3)
    (f reach : Fin 3 → ℕ) (near radius : ℕ)
    (hNested : F.IsNestedIn ambient) (hSize : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hReach : ∀ j, f j < reach j) (hRadius : ∀ j, reach j ≤ radius) (hNearRadius : near ≤ radius)
    (hWidth : ∀ j, 2 * (reach j : ℤ) - (f j : ℤ) ≤ ambient.upper j - ambient.lower j)
    (hGap : ∀ j,
      (F.lower j = ambient.lower j ∨ (near : ℤ) ≤ F.lower j - ambient.lower j) ∧
      (F.upper j = ambient.upper j ∨ (near : ℤ) ≤ ambient.upper j - F.upper j)) :
    ∃ (s : Fin 3 → Bool) (G : HalfOpenLatticeBox 3),
      let a := openCornerAnchor F s
      F.IsNestedIn G ∧ G.IsNestedIn ambient ∧
      (∀ j, openCornerAmbientLo a s G j =
        if openCornerAmbientLo a s ambient j = 0 then 0 else -(near : ℤ)) ∧
      (∀ j, openCornerAmbientHi a s G j = (reach j : ℤ)) ∧
      (∀ j, F.lower j - (G.lower j) ≤ (radius : ℤ) ∧ G.upper j - F.upper j ≤ (radius : ℤ)) := by
  obtain ⟨s, H, _, hHB, _, hEnd, _⟩ :=
    exists_inwardNativeGuard ambient F f reach near radius hNested hSize hReach hRadius hNearRadius hWidth hGap
  let a := openCornerAnchor F s
  let lo (j : Fin 3) := if openCornerAmbientLo a s ambient j = 0 then (0 : ℤ) else -(near : ℤ)
  let G := openCornerBox a s lo (fun j => (reach j : ℤ))
  have hLo (j : Fin 3) : -(near : ℤ) ≤ lo j ∧ lo j ≤ 0 := by
    have hn : (0 : ℤ) ≤ near := Int.natCast_nonneg near
    unfold lo
    split <;> omega
  have hInside (j : Fin 3) : openCornerAmbientLo a s ambient j ≤ lo j := by
    by_cases he : openCornerAmbientLo a s ambient j = 0
    · simp [lo, he]
    have hn := hGap j
    simp only [lo, if_neg he]
    cases hs : s j
    · simp [a, openCornerAnchor, openCornerAmbientLo, hs] at he ⊢
      rcases hn.1 with h | h
      · exact (he (by omega)).elim
      · omega
    · simp [a, openCornerAnchor, openCornerAmbientLo, hs] at he ⊢
      rcases hn.2 with h | h
      · exact (he (by omega)).elim
      · omega
  refine ⟨s, G, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hl := (hLo j).2
    have hr := Int.ofNat_lt.mpr (hReach j)
    have he := hSize j
    have h := hNested j
    cases hs : s j <;> simp [G, a, openCornerBox, openCornerAnchor, hs] <;> omega
  · intro j
    have hi := hInside j
    have hh := hHB j
    have hf := hEnd j
    have hn := (hLo j).2
    have hr := Int.natCast_nonneg (reach j)
    cases hs : s j <;> simp [G, a, openCornerBox, openCornerAmbientLo, openCornerAmbientHi, hs] at hi hf ⊢ <;> omega
  · intro j
    cases hs : s j <;> simp [G, lo, a, openCornerBox, openCornerAmbientLo, hs]
  · intro j
    cases hs : s j <;> simp [G, a, openCornerBox, openCornerAmbientHi, hs]
  · intro j
    have hr := Int.ofNat_le.mpr (hRadius j)
    have hn := Int.ofNat_le.mpr hNearRadius
    have hl := hLo j
    have hf := (hNested j).2.1
    cases hs : s j <;> simp [G, a, openCornerAnchor, openCornerBox, hs] <;> omega

end ContinuousRectangleTilings

end

/-! Jointly reserve guarded native travel on the actual wide endpoint phase. -/
set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings

/-- The raw geometry pays for a coarse guard and both wide landing legs.
The independent collar reserve increases carrier widths, without increasing
the fixed early opening in the physical source footprint. -/
theorem exists_paddedWideGuardAssembly_with_length_bounds_p2mProof_af661fc283df
    (M : ℕ+) (T pad fat enlargement nodeBound tagBound width externalCount : ℕ)
    (collarReserve landingDepth outerDepth : ℕ)
    (hFat : 0 < fat) (hFT : fat ≤ T) (hPad : fat ≤ pad) :
    let mesh := wideNativeGridScale T enlargement
    let wing := wideNativeGridWing T enlargement
    let banBound := nodeBound * width + externalCount
    let extra := paddedWideLandingBudget T enlargement fat tagBound banBound
    let travel := extra + 4 * T + landingDepth
    let near := fat + mesh
    let margin := max fat collarReserve
    let radius := 2 * width + margin + (M : ℕ) + travel + fat + mesh + outerDepth + near
    ∀ {V I : Type} [Fintype V] [Fintype I]
      (B : HalfOpenLatticeBox 3) (F : V → HalfOpenLatticeBox 3)
      (f : V → Fin 3 → ℕ) (owner : I → V) (axis : I → Fin 3) (blocked : Fin 3 → Finset ℤ),
    Fintype.card V ≤ nodeBound → Fintype.card I ≤ tagBound →
    (∀ t, axis t ≠ 2) → (∀ v, (F v).IsNestedIn B) →
    (∀ v j, (F v).upper j - (F v).lower j = (f v j : ℤ)) →
    (∀ v j, 14 * T + 3 * pad ≤ f v j ∧ f v j ≤ width) →
    (∀ j, 2 * ((radius : ℤ) + 2 * mesh) + 1 ≤ B.upper j - B.lower j) →
    (∀ v j, ((F v).lower j = B.lower j ∨ (radius : ℤ) + 4 * mesh ≤ (F v).lower j - B.lower j) ∧
      ((F v).upper j = B.upper j ∨ (radius : ℤ) + 4 * mesh ≤ B.upper j - (F v).upper j)) →
    (Pairwise fun v u => (F v).SeparatedBy (F u) (2 * ((radius : ℤ) + 2 * mesh) + 1)) →
    (∀ j, (blocked j).card ≤ externalCount) →
    let banned (j : Fin 3) := blockedCohortMeshLabels (Finset.univ : Finset V) F T j ∪ blocked j
    ∃ (L : V → Fin 3 → ℕ) (s : V → Fin 3 → Bool) (G : V → HalfOpenLatticeBox 3),
      let reach (v : V) (j : Fin 3) :=
        openCornerReach (f v) (L v) j + travel + fat + mesh + if j = 2 then outerDepth else 0
      let cut (t : I) := ((openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) + fat + wing : ℕ) : ℤ)
      (∀ v j, (M : ℕ) ∣ L v j ∧ f v j + fat ≤ L v j ∧ f v j + collarReserve ≤ L v j) ∧
      (∀ v j, L v j < f v j + margin + M) ∧
      (∀ v, (F v).IsNestedIn (G v) ∧ (G v).IsNestedIn B) ∧
      (∀ v j, IsCoarseAtlasCut B 0 mesh fat j ((G v).lower j) ∧ IsCoarseAtlasCut B 0 mesh fat j ((G v).upper j)) ∧
      (∀ v j, let a := openCornerAnchor (F v) (s v)
        (openCornerAmbientLo a (s v) (G v) j = 0 ∧ openCornerAmbientLo a (s v) B j = 0) ∨
          openCornerAmbientLo a (s v) (G v) j ≤ -(fat : ℤ) - (mesh : ℤ)) ∧
      (∀ v j, (reach v j : ℤ) ≤ openCornerAmbientHi (openCornerAnchor (F v) (s v)) (s v) (G v) j) ∧
      (∀ v j, if s v j then B.lower j + (fat : ℤ) ≤ (G v).lower j
        else (G v).upper j + (fat : ℤ) ≤ B.upper j) ∧
      (∀ v j, (if s v j then (G v).upper j = B.upper j else (G v).lower j = B.lower j) →
        openCornerAmbientLo (openCornerAnchor (F v) (s v)) (s v) (G v) j = 0) ∧
      (∀ v j, (F v).lower j - (G v).lower j ≤ (radius : ℤ) + 2 * mesh ∧
        (G v).upper j - (F v).upper j ≤ (radius : ℤ) + 2 * mesh) ∧
      (Pairwise fun v u => (G v).SeparatedBy (G u) 1) ∧
      let J := Fin ((banBound + Fintype.card I + 1) * (8 * enlargement + 1) + Fintype.card I)
      ∃ (X : ∀ t, FixedApertureBentExit J banned T pad (wing + fat) fat extra
          (F (owner t)) (f (owner t)) (L (owner t)) (s (owner t)) (axis t) (cut t))
        (coarse : I → Site 3),
        (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (X t).far j ∉ banned j) ∧
        (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) ∧
        (∀ t, cut t + ((X t).turn : ℤ) + 3 * (T : ℤ) ≤
          (openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) : ℤ) + extra) ∧
        ∀ t j, j ≠ (2 : Fin 3) →
          let r := (openCornerReach (f (owner t)) (L (owner t)) j : ℤ)
          let z := if j = axis t then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
          r + (fat : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + fat ≤ r + extra := by
  classical
  intro mesh wing banBound extra travel near margin radius V I _ _ B F f owner axis blocked
    hV hI hAxis hF hSize hWidths hWide hGap hPair hBlocked banned
  have hT := hFat.trans_le hFT
  have hfMesh : fat ≤ mesh := hFT.trans (wideNativeGridScale_ge T enlargement)
  have hMesh := hFat.trans_le hfMesh
  choose L hL using fun v : V => exists_openCorner_periodicLengths M (f v) margin
  have hMargins (v : V) (j : Fin 3) :
      (M : ℕ) ∣ L v j ∧ f v j + fat ≤ L v j ∧ f v j + collarReserve ≤ L v j :=
    ⟨(hL v j).1, (Nat.add_le_add_left (le_max_left _ _) _).trans (hL v j).2.1,
      (Nat.add_le_add_left (le_max_right _ _) _).trans (hL v j).2.1⟩
  have hL' (v : V) (j : Fin 3) : f v j ≤ L v j :=
    (Nat.le_add_right _ _).trans (hMargins v j).2.1
  let reach (v : V) (j : Fin 3) :=
    openCornerReach (f v) (L v) j + travel + fat + mesh + if j = 2 then outerDepth else 0
  have hReachEq (v : V) (j : Fin 3) :
      openCornerReach (f v) (L v) j = L v j + if j = 1 then f v j else 0 := by
    fin_cases j <;> simp [openCornerReach]
  have hRange (v : V) (j : Fin 3) : f v j < reach v j ∧ reach v j ≤ radius := by
    have hh := hL' v j
    have hU := (hL v j).2.2
    have hw := (hWidths v j).2
    dsimp only [reach]
    rw [hReachEq]
    dsimp only [radius]
    split <;> split <;> omega
  have hNearRadius : near ≤ radius := by dsimp only [radius]; omega
  have hGapNear (v : V) (j : Fin 3) :
      ((F v).lower j = B.lower j ∨ (near : ℤ) ≤ (F v).lower j - B.lower j) ∧
      ((F v).upper j = B.upper j ∨ (near : ℤ) ≤ B.upper j - (F v).upper j) := by
    have hh := Int.ofNat_le.mpr hNearRadius
    have hm := Int.natCast_nonneg mesh
    exact ⟨(hGap v j).1.imp_right (fun h => by omega), (hGap v j).2.imp_right (fun h => by omega)⟩
  choose s H hFH hHB hNear hReach hGrowth using fun v : V =>
    exists_exactInwardNativeGuard B (F v) (f v) (reach v) near radius (hF v) (hSize v)
      (fun j => (hRange v j).1) (fun j => (hRange v j).2) hNearRadius
      (fun j => by
        have hh := Int.ofNat_le.mpr (hRange v j).2
        have hw := hWide j
        have hm := Int.natCast_nonneg mesh
        have hf := Int.natCast_nonneg (f v j)
        omega) (hGapNear v)
  have hRPos (v : V) (j : Fin 3) : (F v).lower j < (F v).upper j := by
    have hf := (hWidths v j).1
    have hf' := hSize v j
    have ht := Int.natCast_pos.mpr hT
    omega
  have hHPos (v : V) (j : Fin 3) : (H v).lower j < (H v).upper j :=
    ((hFH v j).1.trans_lt ((hRPos v j).trans_le (hFH v j).2.2))
  have hHLo (v : V) (j : Fin 3) : (H v).lower j = B.lower j ∨
      4 * (mesh : ℤ) ≤ (H v).lower j - B.lower j := by
    have h₁ := (hFH v j).1
    have h₂ := (hHB v j).1
    have h₃ := (hGrowth v j).1
    exact (hGap v j).1.imp (fun h => by omega) (fun h => by omega)
  have hHHi (v : V) (j : Fin 3) : (H v).upper j = B.upper j ∨
      4 * (mesh : ℤ) ≤ B.upper j - (H v).upper j := by
    have h₁ := (hFH v j).2.2
    have h₂ := (hHB v j).2.2
    have h₃ := (hGrowth v j).2
    exact (hGap v j).2.imp (fun h => by omega) (fun h => by omega)
  choose G hHG hGB hCuts hCollar using fun v : V =>
    exists_phaseControlledEnclosure B (H v) 0 mesh fat hMesh hfMesh (hHB v) (hHPos v) (hHLo v) (hHHi v)
  have hFG (v : V) : (F v).IsNestedIn (G v) := fun j =>
    ⟨(hHG v j).1.trans (hFH v j).1, (hFH v j).2.1, (hFH v j).2.2.trans (hHG v j).2.2⟩
  have hGNear (v : V) (j : Fin 3) :
      let a := openCornerAnchor (F v) (s v)
      (openCornerAmbientLo a (s v) (G v) j = 0 ∧ openCornerAmbientLo a (s v) B j = 0) ∨
        openCornerAmbientLo a (s v) (G v) j ≤ -(fat : ℤ) - (mesh : ℤ) := by
    intro a
    have h0 := hNear v j
    change openCornerAmbientLo a (s v) (H v) j =
      (if openCornerAmbientLo a (s v) B j = 0 then 0 else -(near : ℤ)) at h0
    have hGH := hHG v j
    have hBG := hGB v j
    by_cases hWall : openCornerAmbientLo a (s v) B j = 0
    · left
      refine ⟨?_, hWall⟩
      rw [if_pos hWall] at h0
      cases hs : s v j <;> simp [openCornerAmbientLo, hs] at h0 hWall ⊢ <;> omega
    · right
      rw [if_neg hWall] at h0
      have hn : (near : ℤ) = (fat : ℤ) + mesh := by simp [near]
      cases hs : s v j <;> simp [openCornerAmbientLo, hs] at h0 ⊢ <;> omega
  have hGReach (v : V) (j : Fin 3) : (reach v j : ℤ) ≤
      openCornerAmbientHi (openCornerAnchor (F v) (s v)) (s v) (G v) j := by
    have hh := hReach v j
    have h := hHG v j
    cases hs : s v j <;> simp [openCornerAmbientHi, hs] at hh ⊢ <;> omega
  have hGrowthG (v : V) (j : Fin 3) : (F v).lower j - (G v).lower j ≤ (radius : ℤ) + 2 * mesh ∧
      (G v).upper j - (F v).upper j ≤ (radius : ℤ) + 2 * mesh := by
    have hu := hGrowth v j
    have h := (hCollar v j).2.2
    omega
  have hFarMargin (v : V) (j : Fin 3) : if s v j then B.lower j + (fat : ℤ) ≤ (G v).lower j
      else (G v).upper j + (fat : ℤ) ≤ B.upper j := by
    have hd := Int.ofNat_lt.mpr (hRange v j).1
    have hf := hGReach v j
    have hc := hGB v j
    have hg := hGrowthG v j
    have hSize' := hSize v j
    have hm := Int.ofNat_le.mpr hfMesh
    have hp := Int.natCast_pos.mpr hMesh
    cases hs : s v j
    · simp [openCornerAmbientHi, openCornerAnchor, hs] at hf ⊢
      rcases (hGap v j).2 with h | h <;> omega
    · simp [openCornerAmbientHi, openCornerAnchor, hs] at hf ⊢
      rcases (hGap v j).1 with h | h <;> omega
  have hNearWall (v : V) (j : Fin 3)
      (h : if s v j then (G v).upper j = B.upper j else (G v).lower j = B.lower j) :
      openCornerAmbientLo (openCornerAnchor (F v) (s v)) (s v) (G v) j = 0 := by
    have hg := hGrowthG v j
    have hp := Int.natCast_pos.mpr hMesh
    cases hs : s v j
    · simp [openCornerAmbientLo, openCornerAnchor, hs] at h ⊢
      rcases (hGap v j).1 with hh | hh <;> omega
    · simp [openCornerAmbientLo, openCornerAnchor, hs] at h ⊢
      rcases (hGap v j).2 with hh | hh <;> omega
  have hClean : Pairwise fun v u => (G v).SeparatedBy (G u) 1 := by
    intro v u hne
    obtain ⟨j, h | h⟩ := hPair hne
    all_goals
      have hv := hGrowthG v j
      have hu := hGrowthG u j
    · exact ⟨j, Or.inl (by omega)⟩
    · exact ⟨j, Or.inr (by omega)⟩
  have hBan (j : Fin 3) : (banned j).card ≤ banBound := by
    have hp := blockedCohortMeshLabels_card_le (Finset.univ : Finset V) F T width j
      (fun v _ => (hSize v j).trans_le (Int.ofNat_le.mpr (hWidths v j).2))
    simp only [Finset.card_univ] at hp
    apply (Finset.card_union_le _ _).trans
    exact Nat.add_le_add (hp.trans (Nat.mul_le_mul_right _ hV)) (hBlocked j)
  refine ⟨L, s, G, hMargins, (fun v j => (hL v j).2.2), fun v => ⟨hFG v, hGB v⟩, hCuts, hGNear, hGReach, hFarMargin, hNearWall,
    hGrowthG, hClean, ?_⟩
  exact exists_paddedWideNativeLandingFamily banned T pad fat extra enlargement tagBound banBound
    (F ∘ owner) (f ∘ owner) (L ∘ owner) (s ∘ owner) axis hT hI hBan hAxis
    (fun t j => (hWidths (owner t) j).1) (fun t => hL' (owner t)) le_rfl



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_paddedWideGuardAssembly_with_length_bounds_p2mProof_af661fc283df := @ContinuousRectangleTilings.exists_paddedWideGuardAssembly_with_length_bounds_p2mProof_af661fc283df
