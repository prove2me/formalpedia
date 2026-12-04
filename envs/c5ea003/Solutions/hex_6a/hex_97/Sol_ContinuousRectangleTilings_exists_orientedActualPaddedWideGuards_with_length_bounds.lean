-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_orientedActualPaddedWideGuards_with_length_bounds
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:19:23.963358+00:00
-- url     : https://prove2.me/submissions/fbc9f6d6-1644-4982-a504-c804f64f0328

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_25.hex_5a.Thm_ContinuousRectangleTilings_exists_paddedWideGuardAssembly_with_length_bounds

/-! Uniformly fill literal event-free slabs of an actual directional problem. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule



theorem DirectionalHoleAdmissible.projected_width_bound {ambient B : HalfOpenLatticeBox 4}
    {movie : Fin 4} {M g₀ B₀ G : ℕ} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible ambient B movie M g₀ B₀ G kind)
    (hKind : kind.isBaseRun = false) (j : Fin 3) :
    (projectedLatticeBox B movie).upper j - (projectedLatticeBox B movie).lower j ≤ (B₀ : ℤ) := by
  cases kind with
  | bounded => exact h.side_condition (movie.succAbove j)
  | movieLong => exact h.side_condition (movie.succAbove j) (Fin.succAbove_ne _ _)
  | baseRun => cases hKind

theorem DirectionalHoleKind.base_gap_of_not_run {movie : Fin 4} (kind : DirectionalHoleKind movie)
    (hKind : kind.isBaseRun = false) (g₀ G : ℕ) (j : Fin 3) :
    kind.requiredGap g₀ G (movie.succAbove j) = G := by
  rw [DirectionalHoleKind.requiredGap.eq_def, if_neg (Fin.succAbove_ne _ _)]
  cases kind <;> first | rfl | cases hKind



end ContinuousRectangleTilings

end

/-! Every raw physical footprint meeting a scheduled short band is
separated in actual base space, including its admissible one-axis runs. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings











theorem physicalMovieBandInventory_projected_separation {ι : Type*}
    (I : Finset ι) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval)
    (G : ℤ) (hWidth : band.upper - band.lower ≤ G)
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) G) :
    (physicalMovieBandInventory I B movie band : Set ι).Pairwise
      fun p q => (projectedLatticeBox (B p) movie).SeparatedBy (projectedLatticeBox (B q) movie) G := by
  intro p hp q hq hpq
  obtain ⟨hIp, z, hz, hzp⟩ := (mem_physicalMovieBandInventory I B movie band p).mp hp
  obtain ⟨hIq, t, ht, htq⟩ := (mem_physicalMovieBandInventory I B movie band q).mp hq
  exact (hSep hIp hIq hpq).projected_of_shortMovieBand movie band.lower band.upper z t hWidth
    ⟨hz.1, hz.2, hzp.1, hzp.2⟩ ⟨ht.1, ht.2, htq.1, htq.2⟩



end ContinuousRectangleTilings

end

/-! Joint wide native geometry for either direction of the literal original movie band. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags

/-- Choose the real coarse guards and both protected wide paths for the
actual finite F/G tags of a movie band. The physical projected separation
is deduced from separation of the original four-dimensional holes. -/
theorem exists_orientedActualPaddedWideGuards_with_length_bounds_p2mProof_e95bd68a4d4e
    (M : ℕ+) (T pad fat enlargement countBound width externalCount : ℕ)
    (wallReserve collarReserve landingDepth outerDepth : ℕ)
    (hFat : 0 < fat) (hFT : fat ≤ T) (hPad : fat ≤ pad) (hReserve : wallReserve < fat) :
    let mesh := wideNativeGridScale T enlargement
    let wing := wideNativeGridWing T enlargement
    let banBound := countBound * width + externalCount
    let extra := paddedWideLandingBudget T enlargement fat (2 * countBound) banBound
    let travel := extra + 4 * T + landingDepth
    let near := fat + mesh
    let margin := max fat collarReserve
    let radius := 2 * width + margin + (M : ℕ) + travel + fat + mesh + outerDepth + near
    ∀ {ι : Type} (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (I : Finset ι)
      (movie : Fin 4) (kind : ι → DirectionalHoleKind movie) (band : EventInterval) (reverse : Bool)
      (minimum clearance : ℕ) (blocked : Fin 3 → Finset ℤ),
    I.card ≤ countBound → 14 * T + 3 * pad ≤ minimum →
    2 * (radius + 2 * mesh) + 1 ≤ clearance → radius + 4 * mesh ≤ clearance →
    band.upper - band.lower ≤ (clearance : ℤ) →
    (∀ j ≠ movie, 2 * ((radius : ℤ) + 2 * mesh) + 1 ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum width clearance (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)) →
    (∀ j, (blocked j).card ≤ externalCount) →
    let S := regularPhysicalMovieBandInventory I B movie kind band
    let V := ↥S
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let level (p : ι) := if reverse then (band.lower + band.upper) - ((B p).lower movie + (len p : ℤ))
      else (B p).lower movie
    let slots := Slot S level len band.lower band.upper
    let F (v : V) := projectedLatticeBox (B v.val) movie
    let f (v : V) (j : Fin 3) := ((F v).upper j - (F v).lower j).toNat
    let owner := eventOwner S level len band.lower band.upper
    let axis := LiteralCohortTags.axis S level len band.lower band.upper
    let ambient := projectedLatticeBox A movie
    let banned (j : Fin 3) := blockedCohortMeshLabels (Finset.univ : Finset V) F T j ∪ blocked j
    ∃ (L : V → Fin 3 → ℕ) (s : V → Fin 3 → Bool) (G : V → HalfOpenLatticeBox 3),
      let reach (v : V) (j : Fin 3) :=
        openCornerReach (f v) (L v) j + travel + fat + mesh + if j = 2 then outerDepth else 0
      let cut (t : slots) := ((openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) + fat + wing : ℕ) : ℤ)
      (∀ v j, (M : ℕ) ∣ L v j ∧ f v j + fat ≤ L v j ∧ f v j + collarReserve ≤ L v j) ∧
      (∀ v j, L v j < f v j + margin + M) ∧
      (∀ v, (F v).IsNestedIn (G v) ∧ (G v).IsNestedIn ambient) ∧
      (∀ v j, IsCoarseAtlasCut ambient 0 mesh fat j ((G v).lower j) ∧ IsCoarseAtlasCut ambient 0 mesh fat j ((G v).upper j)) ∧
      (∀ v j, let a := openCornerAnchor (F v) (s v)
        (openCornerAmbientLo a (s v) (G v) j = 0 ∧ openCornerAmbientLo a (s v) ambient j = 0) ∨
          openCornerAmbientLo a (s v) (G v) j ≤ -(fat : ℤ) - (mesh : ℤ)) ∧
      (∀ v j, (reach v j : ℤ) ≤ openCornerAmbientHi (openCornerAnchor (F v) (s v)) (s v) (G v) j) ∧
      (∀ v j, if s v j then ambient.lower j + (fat : ℤ) ≤ (G v).lower j
        else (G v).upper j + (fat : ℤ) ≤ ambient.upper j) ∧
      (∀ v j, (if s v j then (G v).upper j = ambient.upper j else (G v).lower j = ambient.lower j) →
        openCornerAmbientLo (openCornerAnchor (F v) (s v)) (s v) (G v) j = 0) ∧
      (∀ v j, (F v).lower j - (G v).lower j ≤ (radius : ℤ) + 2 * mesh ∧
        (G v).upper j - (F v).upper j ≤ (radius : ℤ) + 2 * mesh) ∧
      (Pairwise fun v u => (G v).SeparatedBy (G u) 1) ∧
      let J := Fin ((banBound + Fintype.card slots + 1) * (8 * enlargement + 1) + Fintype.card slots)
      ∃ (X : ∀ t, FixedApertureBentExit J banned T pad (wing + fat) fat extra
          (F (owner t)) (f (owner t)) (L (owner t)) (s (owner t)) (axis t) (cut t))
        (coarse : slots → Site 3),
        (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (X t).far j ∉ banned j) ∧
        (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) ∧
        (∀ t, cut t + ((X t).turn : ℤ) + 3 * (T : ℤ) ≤
          (openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) : ℤ) + extra) ∧
        (∀ t, (wallReserve : ℤ) < cut t) ∧
        ∀ t j, j ≠ (2 : Fin 3) →
          let r := (openCornerReach (f (owner t)) (L (owner t)) j : ℤ)
          let z := if j = axis t then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
          r + (fat : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + fat ≤ r + extra := by
  classical
  intro mesh wing banBound extra travel near margin radius ι A B I movie kind band reverse minimum clearance blocked hCount
    hMinimum hGap hWall hBand hAmbient hGeom hSep hBlocked S V len level slots F f owner axis ambient banned
  have hS : S.card ≤ countBound := (regularPhysicalMovieBandInventory_card_le I B movie kind band).trans hCount
  have info (v : V) := (mem_regularPhysicalMovieBandInventory I B movie kind band v.val).mp v.property
  have hI (v : V) := (info v).1.1
  have hMin (v : V) (j : Fin 3) : (minimum : ℤ) ≤ (F v).upper j - (F v).lower j :=
    (hGeom v.val (hI v)).minimum_width (movie.succAbove j)
  have hFN (v : V) : (F v).IsNestedIn ambient :=
    fun j => (hGeom v.val (hI v)).nested (movie.succAbove j)
  have hSize (v : V) (j : Fin 3) : (F v).upper j - (F v).lower j = (f v j : ℤ) :=
    (Int.toNat_of_nonneg ((Int.natCast_nonneg minimum).trans (hMin v j))).symm
  have hWidths (v : V) (j : Fin 3) : 14 * T + 3 * pad ≤ f v j ∧ f v j ≤ width := by
    have hHi := (hGeom v.val (hI v)).projected_width_bound (info v).2 j
    change (F v).upper j - (F v).lower j ≤ (width : ℤ) at hHi
    rw [hSize v j] at hHi
    have hh := hMin v j
    rw [hSize v j] at hh
    exact ⟨hMinimum.trans (Int.ofNat_le.mp hh), Int.ofNat_le.mp hHi⟩
  have hFaces (v : V) (j : Fin 3) :
      ((F v).lower j = ambient.lower j ∨ (radius : ℤ) + 4 * mesh ≤ (F v).lower j - ambient.lower j) ∧
      ((F v).upper j = ambient.upper j ∨ (radius : ℤ) + 4 * mesh ≤ ambient.upper j - (F v).upper j) := by
    have h := (hGeom v.val (hI v)).boundary_gaps (movie.succAbove j)
    rw [(kind v.val).base_gap_of_not_run (info v).2 minimum clearance j] at h
    have hC : (radius : ℤ) + 4 * mesh ≤ clearance := by exact_mod_cast hWall
    exact ⟨h.1.imp_right hC.trans, h.2.imp_right hC.trans⟩
  have hPair : Pairwise fun v w : V => (F v).SeparatedBy (F w) (2 * ((radius : ℤ) + 2 * mesh) + 1) := by
    intro v w hne
    have hv := (mem_physicalMovieBandInventory I B movie band v.val).mpr (info v).1
    have hw := (mem_physicalMovieBandInventory I B movie band w.val).mpr (info w).1
    have hp := physicalMovieBandInventory_projected_separation I B movie band clearance hBand hSep
      hv hw (fun h => hne (Subtype.ext h))
    apply hp.lower_gap
    exact_mod_cast hGap
  have hV : Fintype.card V ≤ countBound := by simpa only [V, Fintype.card_coe] using hS
  have hJ : Fintype.card slots ≤ 2 * countBound := by
    change Fintype.card ↥(tags S level len band.lower band.upper) ≤ _
    rw [Fintype.card_coe]
    exact (card_tags_le S level len band.lower band.upper).trans (Nat.mul_le_mul_left 2 hS)
  obtain ⟨L, s, G, hPeriodic, hUpper, hNest, hCuts, hLeft, hReach, hAway, hWallHit, hGrowth, hGuards,
    X, coarse, hLabels, hInj, hBend, hWindow⟩ :=
    exists_paddedWideGuardAssembly_with_length_bounds M T pad fat enlargement countBound (2 * countBound) width externalCount
    collarReserve landingDepth outerDepth hFat hFT hPad ambient F f owner axis blocked hV hJ
    (axis_ne_vertical S level len band.lower band.upper) hFN hSize hWidths
    (fun j => hAmbient (movie.succAbove j) (Fin.succAbove_ne _ _)) hFaces hPair hBlocked

  refine ⟨L, s, G, hPeriodic, hUpper, hNest, hCuts, hLeft, hReach, hAway, hWallHit, hGrowth, hGuards,
    X, coarse, hLabels, hInj, hBend, ?_, hWindow⟩
  intro t
  change (wallReserve : ℤ) < ((openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) + fat + wing : ℕ) : ℤ)
  exact_mod_cast (show wallReserve <
    openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) + fat + wing by omega)

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_orientedActualPaddedWideGuards_with_length_bounds_p2mProof_e95bd68a4d4e := @ContinuousRectangleTilings.exists_orientedActualPaddedWideGuards_with_length_bounds_p2mProof_e95bd68a4d4e
