-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_shoulderedUpperPrimitives_splitMargins_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:39:20.390933+00:00
-- url     : https://prove2.me/submissions/81230de1-ad5b-4eeb-9fd2-60b791271014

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_57.hex_24.Def_RectangleTilingsCohortCapPattern
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_30.hex_27.Def_RectangleTilingsShoulderedUpperPrimitives
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Theorems.hex_df.hex_da.Thm_ContinuousRectangleTilings_AuxiliaryBasePrimitiveCover_exists_wallSplit_with_indexed_minimum_splitMargins
import Theorems.hex_17.hex_89.Thm_ContinuousRectangleTilings_StationaryColumnCollar_exists_rawStationaryCapCollar_four

/-!
# Local upper cap patterns inside a periodic cohort core

Unchanged core boxes give upper primitives directly. A supplied
cap pattern need cover only the chosen core pieces together with the
physical terminals, with the selected array footprints removed.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

namespace AuxiliaryBasePrimitiveCover

variable {M width : ℕ} {U : Finset (Site 3)} {B : ℕ}



theorem box_subset (C : AuxiliaryBasePrimitiveCover M width B U) (t : Fin C.count) :
    (C.box t).finsetCells ⊆ U := by
  intro u hu
  have hm : u ∈ Finset.univ.biUnion (fun t => (C.box t).finsetCells) :=
    Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hu⟩
  exact C.cover ▸ hm









end AuxiliaryBasePrimitiveCover

namespace CohortCoreCover

variable {M width : ℕ} {U : Finset (Site 3)} (C : CohortCoreCover M width U)















end CohortCoreCover



end ContinuousRectangleTilings

end

/-! Indexed cap collar primitives and their exact stationary remainder. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings



theorem TwoAxisCondition.exists_capCollarPrimitives_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (radius : ℤ) (hR : 0 ≤ radius) :
    ∃ cutoff : ℕ, ∀ (outer inner : HalfOpenLatticeBox 3) (W space : ℤ)
      (movie : Fin 4) (start : ℤ) (height : ℕ),
      inner.IsNestedIn outer →
      (∀ j, (cutoff : ℤ) ≤ inner.upper j - inner.lower j) →
      (∀ j, 2 * radius + (M : ℤ) < inner.upper j - inner.lower j) →
      (∀ j b, let a := annularGridInterval outer inner j (some b)
        a.2 - a.1 = 0 ∨ a.2 - a.1 = W) →
      (∀ j, ∃ b : Bool, (j, b) ∈ StationaryColumnCollar.availableFaces outer inner) →
      0 ≤ space → space + 2 * radius + (M : ℤ) < W → (cutoff : ℤ) ≤ W →
      (M : ℤ) ∣ W → cutoff ≤ height →
      Nonempty (CapCollarPrimitives P M movie start height radius space outer inner) := by
  classical
  obtain ⟨cutoff, build⟩ := StationaryColumnCollar.exists_rawStationaryCapCollar_four hP M hM radius hR
  refine ⟨cutoff, ?_⟩
  intro outer inner W space movie start height hNested hCut hInner hGap hAvail hSpace hW hWC hPeriod hHeight
  obtain ⟨selected, labels, direct, hCount, hRaw, hDis, hDirectDis, hCover, hTile, hZero⟩ :=
    build outer inner W space movie start height hNested hCut hInner hGap hAvail hSpace hW hWC hPeriod hHeight
  let faces := StationaryColumnCollar.availableFaces outer inner
  let index : Fin faces.card ≃ ↥faces := faces.equivFin.symm
  let patch (p : Fin faces.card) := StationaryColumnCollar.facePatch outer inner selected (index p).val
  let portBase := fun p => labels (index p)
  have hEq : (Finset.univ : Finset (Fin faces.card)).biUnion (fun p => (patch p).finsetCells) =
      (Finset.univ : Finset ↥faces).biUnion
        (fun f => (StationaryColumnCollar.facePatch outer inner selected f.val).finsetCells) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, hp⟩ => ⟨index p, hp⟩, fun ⟨f, hf⟩ => ⟨index.symm f, by simpa [patch] using hf⟩⟩
  exact ⟨{
    count := faces.card
    count_le := hCount
    box := patch
    normal := fun p => (index p).val.1
    side := fun p => (index p).val.2
    side_available := fun p => (index p).property
    normal_bounds := fun p => StationaryColumnCollar.facePatch_support outer inner selected (index p).val
    baseline := portBase
    normal_pos := fun p => (hRaw (index p)).1
    periodic := fun p => (hRaw (index p)).2.1
    baselines := fun p => (hRaw (index p)).2.2.1
    clear := fun p => (hRaw (index p)).2.2.2
    disjoint := fun _ _ h => hDis (fun he => h (index.injective he))
    direct := direct
    directDisjoint := hEq.symm ▸ hDirectDis
    cover := hEq.symm ▸ hCover
    positive := hTile
    charge := hZero }⟩

end ContinuousRectangleTilings

end

/-!
# Positive pair clearance from sparse private palette indices

Use physical slot `3*color+1`. A halo of width G fits in the corresponding
three-slot block when G does not exceed one pitch. Actual global palette
separation of the halos gives the literal SeparatedBy G condition required
by the directional filler, including exchanged face/run directions.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical







theorem HalfOpenLatticeBox.separatedBy_zero_of_disjoint {d : ℕ} {B C : HalfOpenLatticeBox d}
    (hB : ∀ i, B.lower i < B.upper i) (hC : ∀ i, C.lower i < C.upper i)
    (hd : Disjoint B.cells C.cells) : B.SeparatedBy C 0 := by
  by_contra hn
  have hBC (i : Fin d) : C.lower i < B.upper i := by
    by_contra h
    exact hn ⟨i, Or.inl (by omega)⟩
  have hCB (i : Fin d) : B.lower i < C.upper i := by
    by_contra h
    exact hn ⟨i, Or.inr (by omega)⟩
  let z : Site d := fun i => max (B.lower i) (C.lower i)
  have hzB : z ∈ B.cells := fun i => ⟨le_max_left _ _, max_lt (hB i) (hBC i)⟩
  have hzC : z ∈ C.cells := fun i => ⟨le_max_right _ _, max_lt (hCB i) (hC i)⟩
  exact Set.disjoint_left.mp hd hzB hzC









end ContinuousRectangleTilings

end

/-! Refine normal outlets after the final collector grid is selected.
Early wall contacts remain literal, and each primitive produces at most
two same-phase pieces regardless of the requested late far distance. -/

set_option autoImplicit false
set_option maxHeartbeats 9200000
noncomputable section

namespace ContinuousRectangleTilings



end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover



theorem exists_wallSplit_with_contactWidth_splitMargins {M transverse bound wall far : ℕ} {U : Finset (Site 3)}
    (C : AuxiliaryBasePrimitiveCover M transverse bound U) (A : HalfOpenLatticeBox 3)
    (hM : 0 < M) (hTransverse : 0 < transverse) (hWallPos : 0 < wall) (hFarPos : 0 < far)
    (hAmbient : U ⊆ A.finsetCells)
    (hRoom : ∀ j, 2 * (far : ℤ) + 2 * ((max wall far : ℕ) : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j)
    (hWall : ∀ p, (C.box p).NormalWallMargins A (C.normal p) wall)
    (hContact : ∀ p, (C.box p).NormalContactWidth A (C.normal p) wall) :
    ∃ D : AuxiliaryBasePrimitiveCover M transverse (2 * bound) U,
      ∃ origin : Fin D.count → Fin C.count,
        (∀ q, D.normal q = C.normal (origin q) ∧ (D.box q).IsNestedIn (C.box (origin q)) ∧
          (D.box q).lower (D.normal q) ≡ (C.box (origin q)).lower (D.normal q) [ZMOD (M : ℤ)]) ∧
        (∀ q, (D.box q).NormalWallMargins A (D.normal q) wall) ∧
        (∀ q, (far : ℤ) ≤ (D.box q).lower (D.normal q) - A.lower (D.normal q) ∨
          (far : ℤ) ≤ A.upper (D.normal q) - (D.box q).upper (D.normal q)) ∧
        ∀ q, (D.box q).NormalContactWidth A (D.normal q) wall := by
  classical
  let contact (p : Fin C.count) :=
    (C.box p).lower (C.normal p) = A.lower (C.normal p) ∨ (C.box p).upper (C.normal p) = A.upper (C.normal p)
  let minimum (p : Fin C.count) := if contact p then wall else 1
  have hMinPos (p : Fin C.count) : 0 < minimum p := by
    by_cases hp : contact p <;> simp [minimum, hp, hWallPos]
  have hMin (p : Fin C.count) : minimum p ≤ wall := by
    by_cases hp : contact p
    · exact (if_pos hp).le
    · exact (if_neg hp).trans_le (Nat.succ_le_of_lt hWallPos)
  have hNormal (p : Fin C.count) : (minimum p : ℤ) ≤ (C.box p).upper (C.normal p) - (C.box p).lower (C.normal p) := by
    by_cases hp : contact p
    · rw [show minimum p = wall from if_pos hp]
      exact hContact p hp
    · have h := (C.geometry p).supportPositive
      rw [show minimum p = 1 from if_neg hp]
      omega
  have hRoom' (p : Fin C.count) : let j := C.normal p
      2 * (far : ℤ) + 2 * ((max (max (minimum p) wall) far : ℕ) : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j := by
    dsimp only
    rw [max_eq_right (hMin p)]
    exact hRoom (C.normal p)
  obtain ⟨D, origin, hOrigin, hMargins, hWidths, hFar⟩ :=
    C.exists_wallSplit_with_indexed_minimum_splitMargins A minimum hM hTransverse hMinPos hFarPos hNormal hAmbient hRoom' hWall
  refine ⟨D, origin, hOrigin, hMargins, hFar, fun q hc => ?_⟩
  obtain ⟨hnormal, hNest, _⟩ := hOrigin q
  have h₁ := (hNest (D.normal q)).1
  have h₂ := (hNest (D.normal q)).2.2
  obtain ⟨hl, hu⟩ := hWall (origin q)
  rw [← hnormal] at hl hu
  have hp : contact (origin q) := by
    change (C.box (origin q)).lower (C.normal (origin q)) = A.lower (C.normal (origin q)) ∨
      (C.box (origin q)).upper (C.normal (origin q)) = A.upper (C.normal (origin q))
    rw [← hnormal]
    have hBp := Int.natCast_pos.mpr hWallPos
    rcases hc with h | h
    · rcases hl with hl | hl
      · exact Or.inl hl
      · exfalso
        omega
    · rcases hu with hu | hu
      · exact Or.inr hu
      · exfalso
        omega
  have h := hWidths q
  rwa [show minimum (origin q) = wall from if_pos hp] at h

end ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover

end

/-! Literal upper primitives from the actual shouldered cohort. -/
set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option maxRecDepth 14000
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.isNestedIn_paletteHalo {d : ℕ} (R : HalfOpenLatticeBox d)
    (W : ℕ) (hR : ∀ j, R.lower j ≤ R.upper j) : R.IsNestedIn (paletteHalo R W) := by
  intro j
  have h := Int.natCast_nonneg W
  exact ⟨by change R.lower j - (W : ℤ) ≤ R.lower j; omega,
    hR j, by change R.upper j ≤ R.upper j + (W : ℤ); omega⟩

theorem HalfOpenLatticeBox.separatedBy_of_disjoint_paletteHalo {d : ℕ} {A R : HalfOpenLatticeBox d}
    (hA : ∀ j, A.lower j < A.upper j) (hR : ∀ j, R.lower j < R.upper j) {W : ℕ}
    (h : Disjoint A.finsetCells (paletteHalo R W).finsetCells) : A.SeparatedBy R (W : ℤ) := by
  have h0 := Int.natCast_nonneg W
  have hHalo (j : Fin d) : (paletteHalo R W).lower j < (paletteHalo R W).upper j := by
    change R.lower j - (W : ℤ) < R.upper j + (W : ℤ)
    have := hR j
    omega
  obtain ⟨j, h | h⟩ := HalfOpenLatticeBox.separatedBy_zero_of_disjoint hA hHalo
    (Set.disjoint_left.mpr fun x hx hy => Finset.disjoint_left.mp h
      ((A.mem_finsetCells_iff x).mpr hx) (((paletteHalo R W).mem_finsetCells_iff x).mpr hy))
  · change A.upper j + 0 ≤ R.lower j - (W : ℤ) at h
    exact ⟨j, Or.inl (by omega)⟩
  · change R.upper j + (W : ℤ) + 0 ≤ A.lower j at h
    exact ⟨j, Or.inr (by omega)⟩

namespace ProjectedArray.PhysicalCohortArrayPattern



end ProjectedArray.PhysicalCohortArrayPattern



theorem TwoAxisCondition.exists_shoulderedUpperPrimitives_splitMargins_four_p2mProof_0a04787eaaf3 {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (radius : ℤ) (hRadius : 0 < radius) :
    ∃ cutoff : ℕ, ∀ {τ : Type} [Fintype τ] (A : HalfOpenLatticeBox 3)
      (movie : Fin 4) (start : ℤ) (height reserve far bound transverse W : ℕ)
      (space : ℤ) (arena : Finset (Site 3)) (atom : τ → HalfOpenLatticeBox 3),
    let upper (q : τ) := paletteHalo (atom q) W
    let holes := Finset.univ.biUnion (fun q => (upper q).finsetCells)
    ∀ H : AuxiliaryBasePrimitiveCover M transverse bound (arena \ holes),
    arena ⊆ A.finsetCells →
    (∀ q, (upper q).finsetCells ⊆ arena) →
    (∀ q j, A.lower j + (reserve : ℤ) ≤ (upper q).lower j ∧
      (upper q).upper j + (reserve : ℤ) ≤ A.upper j) →
    (Pairwise fun p q => Disjoint (upper p).finsetCells (upper q).finsetCells) →
    (∀ q j, (cutoff : ℤ) ≤ (atom q).upper j - (atom q).lower j) →
    (∀ q j, 2 * radius + (M : ℤ) < (atom q).upper j - (atom q).lower j) →
    0 ≤ space → space + 2 * radius + (M : ℤ) < W → (cutoff : ℤ) ≤ W →
    (M : ℕ) ∣ W → cutoff ≤ height → 0 < transverse →
    2 * radius + (M : ℤ) + 1 ≤ transverse → 0 < reserve →
    reserve ≤ far →
    (∀ j, 2 * (far : ℤ) + 2 * ((max reserve far : ℕ) : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j) →
    (∀ q j, (far : ℤ) ≤ (upper q).lower j - A.lower j ∨ (far : ℤ) ≤ A.upper j - (upper q).upper j) →
    (∀ p, (H.box p).NormalWallMargins A (H.normal p) reserve ∧
      (H.box p).NormalContactWidth A (H.normal p) reserve) →
    ∃ D : ShoulderedUpperPrimitives P M movie A start height reserve
        (2 * bound + 6 * Fintype.card τ) radius space arena atom,
      ∀ p : Fin D.count, let j := D.normal p
      (far : ℤ) ≤ (D.box p).lower j - A.lower j ∨ (far : ℤ) ≤ A.upper j - (D.box p).upper j := by
  classical
  obtain ⟨cutoff, build⟩ := hP.exists_capCollarPrimitives_four M hM radius hRadius.le
  refine ⟨cutoff, ?_⟩
  intro τ _ A movie start height reserve far bound transverse W space arena atom upper holes H
    hArena hUpper hInset hPair hCutoff hWidth hSpace hWide hWMin hWM hTime hTrans hOffset hReserve hFarFloor hRoom hFarUpper hWalls
  have hSpaceW : space ≤ (W : ℤ) := by
    have := Int.natCast_nonneg (M : ℕ)
    omega
  have hAtomPos (q : τ) (j : Fin 3) : (atom q).lower j < (atom q).upper j := by
    have h := hWidth q j
    have := Int.natCast_nonneg (M : ℕ)
    omega
  have hAtomNest (q : τ) : (atom q).IsNestedIn (upper q) :=
    (atom q).isNestedIn_paletteHalo W (fun j => (hAtomPos q j).le)
  have hWPos : (0 : ℤ) < (W : ℤ) := by
    have := Int.natCast_nonneg (M : ℕ)
    omega
  let C (q : τ) := Classical.choice (build (upper q) (atom q) W space movie start height (hAtomNest q)
    (hCutoff q) (hWidth q)
    (fun j b => Or.inr (by
      cases b <;> simp [annularGridInterval, upper, paletteHalo]))
    (fun j => ⟨true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [annularGridInterval, upper, paletteHalo] using
        (lt_add_of_pos_right ((atom q).upper j) hWPos)⟩⟩)
    hSpace hWide hWMin (Int.natCast_dvd_natCast.mpr hWM) hTime)
  obtain ⟨D, origin, hOrigin, hWall, hFar, hContact⟩ :=
    H.exists_wallSplit_with_contactWidth_splitMargins A M.pos hTrans hReserve (hReserve.trans_le hFarFloor)
      (Finset.sdiff_subset.trans hArena) hRoom (fun p => (hWalls p).1) (fun p => (hWalls p).2)
  let K := Fin D.count ⊕ Σ q : τ, Fin (C q).count
  let e : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  let B : K → HalfOpenLatticeBox 3 := Sum.elim D.box (fun p => (C p.1).box p.2)
  let n : K → Fin 3 := Sum.elim D.normal (fun p => (C p.1).normal p.2)
  let offset := roundUpMultiple (M : ℕ) radius
  have hRound := roundUpMultiple_spec M.pos radius
  change (M : ℤ) ∣ offset ∧ radius ≤ offset ∧ offset < radius + (M : ℤ) at hRound
  let baseline : K → Site 3 := Sum.elim (fun p j => (D.box p).lower j + offset)
    (fun p => (C p.1).baseline p.2)
  let directs (q : τ) := (C q).direct
  let direct := Finset.univ.biUnion directs
  have hCount : Fintype.card K ≤ 2 * bound + 6 * Fintype.card τ := by
    have hTail : Fintype.card (Σ q : τ, Fin (C q).count) ≤ 6 * Fintype.card τ := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin, Nat.mul_comm 6]
      simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using
        Finset.sum_le_sum (s := (Finset.univ : Finset τ)) (fun q _ => (C q).count_le)
    simpa only [K, Fintype.card_sum, Fintype.card_fin] using Nat.add_le_add D.count_le hTail
  have hCollarSub (q : τ) (p : Fin (C q).count) :
      ((C q).box p).finsetCells ⊆ (upper q).finsetCells \ (atom q).finsetCells := by
    intro u hu
    rw [← (C q).cover]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩)
  have hDirectSub (q : τ) : directs q ⊆ (upper q).finsetCells \ (atom q).finsetCells := by
    rw [← (C q).cover]
    exact Finset.subset_union_right
  have hHoles (q : τ) : (upper q).finsetCells ⊆ holes :=
    fun u hu => Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hu⟩
  have hOutside (p : Fin D.count) (q : τ) : Disjoint (D.box p).finsetCells (upper q).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (Finset.mem_sdiff.mp (D.box_subset p hu)).2 (hHoles q hv)
  have hDis : Pairwise fun p q => Disjoint (B p).finsetCells (B q).finsetCells := by
    rintro (p | ⟨p, u⟩) (q | ⟨q, v⟩) hn
    · exact D.disjoint (fun h => hn (congrArg Sum.inl h))
    · exact (hOutside p q).mono_right ((hCollarSub q v).trans Finset.sdiff_subset)
    · exact (hOutside q p).symm.mono_left ((hCollarSub p u).trans Finset.sdiff_subset)
    · by_cases h : p = q
      · subst q
        exact (C p).disjoint (fun he => hn (congrArg Sum.inr (congrArg (Sigma.mk p) he)))
      · exact (hPair h).mono ((hCollarSub p u).trans Finset.sdiff_subset) ((hCollarSub q v).trans Finset.sdiff_subset)
  have hBase (p : K) (j : Fin 3) (hj : j ≠ n p) :
      (B p).lower j + radius ≤ baseline p j ∧ baseline p j + radius < (B p).upper j ∧
      (M : ℤ) ∣ baseline p j - (B p).lower j := by
    cases p with
    | inl p =>
      have h := (D.geometry p).transverseFat j hj
      change (D.box p).lower j + radius ≤ (D.box p).lower j + offset ∧
        (D.box p).lower j + offset + radius < (D.box p).upper j ∧
        (M : ℤ) ∣ (D.box p).lower j + offset - (D.box p).lower j
      rw [add_sub_cancel_left]
      exact ⟨by omega, by omega, hRound.1⟩
    | inr p => exact (C p.1).baselines p.2 j hj
  have hNormal (p : K) : (B p).lower (n p) < (B p).upper (n p) := by
    cases p with
    | inl p => exact (D.geometry p).supportPositive
    | inr p => exact (C p.1).normal_pos p.2
  have hPeriod (p : K) : (M : ℤ) ∣ (B p).upper (n p) - (B p).lower (n p) := by
    cases p with
    | inl p => exact (D.geometry p).supportPeriod
    | inr p => exact (C p.1).periodic p.2
  have hPos (p : K) (j : Fin 3) : (B p).lower j < (B p).upper j := by
    by_cases h : j = n p
    · subst j
      exact hNormal p
    · have h := hBase p j h
      omega
  have hBArena (p : K) : (B p).finsetCells ⊆ arena := by
    cases p with
    | inl p => exact (D.box_subset p).trans Finset.sdiff_subset
    | inr p => exact ((hCollarSub p.1 p.2).trans Finset.sdiff_subset).trans (hUpper p.1)
  have hNested (p : K) : (B p).IsNestedIn A :=
    HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (hPos p) ((hBArena p).trans hArena)
  have hProtected (p : K) : (B p).NormalWallMargins A (n p) reserve ∧
      ((reserve : ℤ) ≤ (B p).lower (n p) - A.lower (n p) ∨
        (reserve : ℤ) ≤ A.upper (n p) - (B p).upper (n p)) ∧
      (B p).NormalContactWidth A (n p) reserve := by
    cases p with
    | inl p =>
      have h := Int.ofNat_le.mpr hFarFloor
      exact ⟨hWall p, (hFar p).imp (h.trans ·) (h.trans ·), hContact p⟩
    | inr p =>
      let k : K := .inr p
      let j := n k
      have h := hInset p.1 j
      have hn := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset (hPos k)
        ((hCollarSub p.1 p.2).trans Finset.sdiff_subset) j
      change (B k).NormalWallMargins A j reserve ∧
        ((reserve : ℤ) ≤ (B k).lower j - A.lower j ∨ (reserve : ℤ) ≤ A.upper j - (B k).upper j) ∧
        (B k).NormalContactWidth A j reserve
      have hl : (reserve : ℤ) ≤ (B k).lower j - A.lower j := by omega
      have hu : (reserve : ℤ) ≤ A.upper j - (B k).upper j := by omega
      exact ⟨⟨Or.inr hl, Or.inr hu⟩, Or.inl hl, fun hc => by
        have hr := Int.natCast_pos.mpr hReserve
        change (B k).lower j = A.lower j ∨ (B k).upper j = A.upper j at hc
        rcases hc with h | h <;> omega⟩
  have hStrong (p : K) : (far : ℤ) ≤ (B p).lower (n p) - A.lower (n p) ∨
      (far : ℤ) ≤ A.upper (n p) - (B p).upper (n p) := by
    cases p with
    | inl p => exact hFar p
    | inr p =>
      let k : K := .inr p
      let j := n k
      have hn := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset (hPos k)
        ((hCollarSub p.1 p.2).trans Finset.sdiff_subset) j
      change (far : ℤ) ≤ (B k).lower j - A.lower j ∨ (far : ℤ) ≤ A.upper j - (B k).upper j
      rcases hFarUpper p.1 j with hl | hu
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  have hClear (p : K) (q : τ) (Q : HalfOpenLatticeBox 3) (hQ : Q.IsNestedIn (B p))
      (hQp : ∀ j, Q.lower j < Q.upper j)
      (hQbase : ∀ j ≠ n p, baseline p j ≤ Q.lower j ∧ Q.upper j ≤ baseline p j + radius) :
      Q.SeparatedBy (atom q) space := by
    cases p with
    | inl p =>
      exact (HalfOpenLatticeBox.separatedBy_of_disjoint_paletteHalo hQp (hAtomPos q)
        ((hOutside p q).mono_left hQ.finsetCells_subset)).lower_gap hSpaceW
    | inr p =>
      by_cases he : p.1 = q
      · subst q
        exact (C p.1).clear p.2 Q hQbase
      · exact (HalfOpenLatticeBox.separatedBy_of_disjoint_paletteHalo hQp (hAtomPos q)
          ((hPair he).mono_left (hQ.finsetCells_subset.trans ((hCollarSub p.1 p.2).trans Finset.sdiff_subset)))).lower_gap hSpaceW
  have hPositive : FiniteRegionTiling P (extrudedRegion movie start height direct) := by
    change FiniteRegionTiling P (extrudedRegion movie start height (Finset.univ.biUnion directs))
    rw [extrudedRegion_biUnion]
    exact FiniteRegionTiling.biUnion _ _ (fun p _ q _ h => extrudedRegion_disjoint _ _ _
      ((hPair h).mono ((hDirectSub p).trans Finset.sdiff_subset) ((hDirectSub q).trans Finset.sdiff_subset))) (fun p _ => (C p).positive)
  let boxes := Finset.univ.biUnion fun p : Fin (Fintype.card K) => (B (e p)).finsetCells
  have hIndex (u : Site 3) : u ∈ boxes ↔ ∃ p : K, u ∈ (B p).finsetCells := by
    simp only [boxes, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, h⟩ => ⟨e p, h⟩, fun ⟨p, h⟩ => ⟨e.symm p, by simpa only [e.apply_symm_apply]⟩⟩
  have hClearDirect : Disjoint boxes direct := by
    apply Finset.disjoint_left.mpr
    intro u hb hd
    obtain ⟨p, hp⟩ := (hIndex u).mp hb
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hd
    cases p with
    | inl p => exact Finset.disjoint_left.mp (hOutside p q) hp (Finset.mem_sdiff.mp (hDirectSub q hq)).1
    | inr p =>
      by_cases he : p.1 = q
      · subst q
        exact Finset.disjoint_left.mp (C p.1).directDisjoint
          (Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _, hp⟩) hq
      · exact Finset.disjoint_left.mp (hPair he) (Finset.mem_sdiff.mp (hCollarSub p.1 p.2 hp)).1
          (Finset.mem_sdiff.mp (hDirectSub q hq)).1
  have hCover : boxes ∪ direct = arena \ Finset.univ.biUnion (fun q => (atom q).finsetCells) := by
    ext u
    simp only [direct, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and]
    rw [hIndex u]
    constructor
    · rintro (⟨p, hp⟩ | ⟨q, hq⟩)
      · refine ⟨hBArena p hp, ?_⟩
        rintro ⟨q, hq⟩
        have ho := (hAtomNest q).finsetCells_subset hq
        cases p with
        | inl p => exact Finset.disjoint_left.mp (hOutside p q) hp ho
        | inr p =>
          by_cases he : p.1 = q
          · subst q
            exact (Finset.mem_sdiff.mp (hCollarSub p.1 p.2 hp)).2 hq
          · exact Finset.disjoint_left.mp (hPair he) (Finset.mem_sdiff.mp (hCollarSub p.1 p.2 hp)).1 ho
      · have hd := Finset.mem_sdiff.mp (hDirectSub q hq)
        exact ⟨hUpper q hd.1, fun ⟨p, hp⟩ => by
          by_cases h : q = p
          · subst p
            exact hd.2 hp
          · exact Finset.disjoint_left.mp (hPair h) hd.1 ((hAtomNest p).finsetCells_subset hp)⟩
    · rintro ⟨hu, hn⟩
      by_cases h : u ∈ holes
      · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp h
        have hAnn : u ∈ (upper q).finsetCells \ (atom q).finsetCells :=
          Finset.mem_sdiff.mpr ⟨hq, fun h => hn ⟨q, h⟩⟩
        rw [← (C q).cover] at hAnn
        rcases Finset.mem_union.mp hAnn with hPrim | hDirect
        · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hPrim
          exact Or.inl ⟨.inr ⟨q, p⟩, hp⟩
        · exact Or.inr ⟨q, hDirect⟩
      · have hd : u ∈ arena \ holes := Finset.mem_sdiff.mpr ⟨hu, h⟩
        rw [← D.cover] at hd
        obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hd
        exact Or.inl ⟨.inl p, hp⟩
  exact ⟨{
    count := Fintype.card K
    count_le := hCount
    box := B ∘ e
    normal := n ∘ e
    baseline := baseline ∘ e
    ambient := fun p => hNested (e p)
    normal_pos := fun p => hNormal (e p)
    periodic := fun p => hPeriod (e p)
    baselines := fun p => hBase (e p)
    wall := fun p => hProtected (e p)
    clear := fun p => hClear (e p)
    direct := direct
    positive := hPositive
    disjoint := fun _ _ h => hDis (fun h' => h (e.injective h'))
    cover := hCover
    directDisjoint := hClearDirect }, fun p => hStrong (e p)⟩



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_shoulderedUpperPrimitives_splitMargins_four_p2mProof_0a04787eaaf3 := @ContinuousRectangleTilings.TwoAxisCondition.exists_shoulderedUpperPrimitives_splitMargins_four_p2mProof_0a04787eaaf3
