-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_constructedPositiveSingleMove_withReservedContinuingCutoff_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:21:51.887875+00:00
-- url     : https://prove2.me/submissions/6a6e6de4-d1ed-47ac-b1df-b82595ede3b6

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_18.hex_5b.Def_RectangleTilingsUniformSingleMovePhase
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_b2.hex_58.Def_RectangleTilingsFixedMeshPlaneChart
import Definitions.hex_94.hex_d1.Def_RectangleTilingsTwoWindowGridPhase
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_78.hex_21.Def_RectangleTilingsPhaseTerminalNormalMargins
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Theorems.hex_60.hex_63.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_fixedMeshStationaryFamily_four
import Theorems.hex_02.hex_91.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_singleMovePhase_four
import Theorems.hex_ce.hex_11.Thm_ContinuousRectangleTilings_SelectedLiteralPhaseWindow_singleMove_actualBlockGeometry

/-! A common fixed residue grid in the interior is compatible with
arbitrary literal ambient walls. Only the first and last actual cut
gaps need their fixed minimum clearance. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace ContinuousRectangleTilings

theorem fixedGridWallCuts_gap (mesh : ℕ) (lo hi phase : ℤ) (levels : Finset ℤ)
    (hSpan : (mesh : ℤ) ≤ hi - lo)
    (hTag : ∀ x ∈ levels, x = lo ∨ x = hi ∨
      lo + (mesh : ℤ) ≤ x ∧ x + (mesh : ℤ) ≤ hi ∧ x ≡ phase [ZMOD (mesh : ℤ)]) :
    ∀ x y, x ∈ levels → y ∈ levels → x < y → (mesh : ℤ) ≤ y - x := by
  intro x y hx hy hxy
  have hm : (0 : ℤ) ≤ mesh := Int.natCast_nonneg _
  rcases hTag x hx with rfl | rfl | ⟨hxl, hxu, hxp⟩ <;>
    rcases hTag y hy with rfl | rfl | ⟨hyl, hyu, hyp⟩
  all_goals first | omega | exact Int.le_of_dvd (sub_pos.mpr hxy) (Int.modEq_iff_dvd.mp (hxp.trans hyp.symm))



end ContinuousRectangleTilings

/-! Choose a common fixed mesh phase before rounding any stationary
ribs. Only two literal endpoint windows enter the exclusion catalogue,
so the numerical mesh requirement is independent of channel count. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem exists_twoWindowGridPhase (period mesh bound depth : ℕ) (hPeriod : 0 < period)
    (hMesh : twoWindowGridPhaseWidth period bound depth ≤ mesh)
    (lower upper : Bool → ℤ) (residue : ℤ)
    (hWidth : ∀ w, upper w - lower w ≤ (bound : ℤ)) :
    ∃ phase : ℤ, 0 ≤ phase ∧ phase < (mesh : ℤ) ∧ phase ≡ residue [ZMOD (period : ℤ)] ∧
      ∀ w (k : ℤ), phase + k * (mesh : ℤ) ≤ lower w - (depth : ℤ) ∨
        upper w + (depth : ℤ) ≤ phase + k * (mesh : ℤ) := by
  classical
  let radius := bound + depth
  have hSize : radius < mesh := by
    dsimp only [twoWindowGridPhaseWidth, endpointAvoidanceWidth, radius] at *
    omega
  have hMeshPos : (0 : ℤ) < mesh := Int.natCast_pos.mpr (by omega)
  let rem (w : Bool) := lower w % (mesh : ℤ)
  let forbidden := (Finset.univ : Finset Bool).biUnion fun w =>
    (Finset.univ : Finset (Fin 3)).image fun t => rem w + ((t.val : ℤ) - 1) * (mesh : ℤ)
  have hCard : forbidden.card ≤ 6 := by
    calc
      forbidden.card ≤ ∑ w : Bool, ((Finset.univ : Finset (Fin 3)).image
          (fun t => rem w + ((t.val : ℤ) - 1) * (mesh : ℤ))).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Bool, 3 := Finset.sum_le_sum fun w _ => by
        exact Finset.card_image_le.trans (by simp)
      _ = 6 := by simp
  obtain ⟨phase, hLo, hHi, hPhase, hAvoid⟩ := exists_residueCorrect_avoiding_endpoints forbidden 6 period radius
    0 residue hCard hPeriod
  have hPhaseMesh : phase < (mesh : ℤ) := by
    have hs := Int.ofNat_le.mpr hMesh
    change phase < 0 + (twoWindowGridPhaseWidth period bound depth : ℤ) at hHi
    omega
  refine ⟨phase, hLo, hPhaseMesh, hPhase, ?_⟩
  intro w k
  by_contra! hBad
  have hRemLo : 0 ≤ rem w := Int.emod_nonneg _ hMeshPos.ne'
  have hRemHi : rem w < (mesh : ℤ) := Int.emod_lt_of_pos _ hMeshPos
  let c := k - lower w / (mesh : ℤ)
  have hEuclid : rem w + (mesh : ℤ) * (lower w / (mesh : ℤ)) = lower w :=
    Int.emod_add_mul_ediv _ _
  have hDelta : phase + k * (mesh : ℤ) - lower w = phase - rem w + c * (mesh : ℤ) := by
    dsimp only [c]
    linear_combination hEuclid
  have hRadius : ((radius : ℕ) : ℤ) < (mesh : ℤ) := Int.ofNat_lt.mpr hSize
  have hDeltaBounds : -(radius : ℤ) ≤ phase + k * (mesh : ℤ) - lower w ∧
      phase + k * (mesh : ℤ) - lower w ≤ (radius : ℤ) := by
    have hw := hWidth w
    dsimp only [radius]
    push_cast
    constructor <;> omega
  have hcLower : -1 ≤ c := by
    by_contra! hc
    have hp := mul_le_mul_of_nonneg_right (by omega : c ≤ -2) hMeshPos.le
    nlinarith
  have hcUpper : c ≤ 1 := by
    by_contra! hc
    have hp := mul_le_mul_of_nonneg_right (by omega : 2 ≤ c) hMeshPos.le
    nlinarith
  let t : Fin 3 := ⟨(1 - c).toNat, by omega⟩
  have ht : (t.val : ℤ) - 1 = -c := by
    change (((1 - c).toNat : ℕ) : ℤ) - 1 = -c
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hMem : rem w + ((t.val : ℤ) - 1) * (mesh : ℤ) ∈ forbidden :=
    Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
  have h := hAvoid _ hMem
  have hEq : phase - (rem w + ((t.val : ℤ) - 1) * (mesh : ℤ)) =
      phase + k * (mesh : ℤ) - lower w := by rw [ht, hDelta]; ring
  rw [hEq] at h
  exact (not_lt_of_ge (abs_le.mpr hDeltaBounds)) h

theorem exists_twoWindowPlaneGridPhase (period mesh bound depth : ℕ) (hPeriod : 0 < period)
    (hMesh : twoWindowGridPhaseWidth period bound depth ≤ mesh)
    (window : Bool → HalfOpenLatticeBox 2) (residue : Site 2)
    (hWidth : ∀ w j, (window w).upper j - (window w).lower j ≤ (bound : ℤ)) :
    ∃ phase : Site 2, (∀ j, 0 ≤ phase j ∧ phase j < (mesh : ℤ) ∧
      phase j ≡ residue j [ZMOD (period : ℤ)]) ∧
      ∀ w j (k : ℤ), phase j + k * (mesh : ℤ) ≤ (window w).lower j - (depth : ℤ) ∨
        (window w).upper j + (depth : ℤ) ≤ phase j + k * (mesh : ℤ) := by
  choose phase hLo hHi hResidue hAvoid using fun j : Fin 2 =>
    exists_twoWindowGridPhase period mesh bound depth hPeriod hMesh
      (fun w => (window w).lower j) (fun w => (window w).upper j) (residue j) (fun w => hWidth w j)
  exact ⟨phase, fun j => ⟨hLo j, hHi j, hResidue j⟩, fun w j k => hAvoid j w k⟩

end ContinuousRectangleTilings

end

/-! The actual finite common grid contains the two literal walls and
all fixed-phase lines at distance at least one mesh from them. It is
available before any rib is rounded and also when there are no ribs. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem wallTrimmedGridCuts_walls (lo hi phase : ℤ) (mesh : ℕ) :
    lo ∈ wallTrimmedGridCuts lo hi phase mesh ∧ hi ∈ wallTrimmedGridCuts lo hi phase mesh :=
  ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩

theorem wallTrimmedGridCuts_gap (lo hi phase : ℤ) (mesh : ℕ) (hSpan : (mesh : ℤ) ≤ hi - lo) :
    ∀ x y, x ∈ wallTrimmedGridCuts lo hi phase mesh → y ∈ wallTrimmedGridCuts lo hi phase mesh →
      x < y → (mesh : ℤ) ≤ y - x := by
  apply fixedGridWallCuts_gap mesh lo hi phase _ hSpan
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Or.inl rfl
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Or.inr (Or.inl rfl)
  obtain ⟨hBounds, hPhase⟩ := Finset.mem_filter.mp hx
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hBounds
  exact Or.inr (Or.inr ⟨hl, by omega, hPhase⟩)

theorem wallTrimmedGridCuts_avoidWindow (lo hi phase : ℤ) (mesh depth : ℕ)
    (a b : ℤ) (hLower : lo + (depth : ℤ) ≤ a) (hUpper : b + (depth : ℤ) ≤ hi)
    (hLines : ∀ k : ℤ, phase + k * (mesh : ℤ) ≤ a - (depth : ℤ) ∨
      b + (depth : ℤ) ≤ phase + k * (mesh : ℤ)) :
    ∀ q ∈ wallTrimmedGridCuts lo hi phase mesh,
      q ≤ a - (depth : ℤ) ∨ b + (depth : ℤ) ≤ q := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact Or.inl (by omega)
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact Or.inr hUpper
  have hp := (Finset.mem_filter.mp hq).2
  have hd : (mesh : ℤ) ∣ q - phase := Int.modEq_iff_dvd.mp hp.symm
  obtain ⟨k, hk⟩ := hd
  have he : q = phase + k * (mesh : ℤ) := by rw [mul_comm] at hk; omega
  rw [he]
  exact hLines k

theorem exists_sharedWindowPlaneGrid (period mesh bound depth : ℕ) (hPeriod : 0 < period)
    (hMesh : twoWindowGridPhaseWidth period bound depth ≤ mesh)
    (B : HalfOpenLatticeBox 2) (window : Bool → HalfOpenLatticeBox 2) (residue : Site 2)
    (hSpan : ∀ j, (mesh : ℤ) ≤ B.upper j - B.lower j)
    (hWidth : ∀ w j, (window w).upper j - (window w).lower j ≤ (bound : ℤ))
    (hWalls : ∀ w j, B.lower j + (depth : ℤ) ≤ (window w).lower j ∧
      (window w).upper j + (depth : ℤ) ≤ B.upper j) :
    ∃ phase : Site 2, (∀ j, 0 ≤ phase j ∧ phase j < (mesh : ℤ) ∧
      phase j ≡ residue j [ZMOD (period : ℤ)]) ∧
    let levels := fun j => wallTrimmedGridCuts (B.lower j) (B.upper j) (phase j) mesh
    (∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j) ∧
    (∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (mesh : ℤ) ≤ y - x) ∧
    ∀ w j q, q ∈ levels j → q ≤ (window w).lower j - (depth : ℤ) ∨
      (window w).upper j + (depth : ℤ) ≤ q := by
  obtain ⟨phase, hPhase, hLines⟩ := exists_twoWindowPlaneGridPhase period mesh bound depth hPeriod hMesh window residue hWidth
  refine ⟨phase, hPhase, ?_⟩
  intro levels
  refine ⟨fun j => wallTrimmedGridCuts_walls _ _ _ _, fun j => wallTrimmedGridCuts_gap _ _ _ _ (hSpan j), ?_⟩
  intro w j
  exact wallTrimmedGridCuts_avoidWindow _ _ _ _ depth _ _ (hWalls w j).1 (hWalls w j).2 (hLines w j)

end ContinuousRectangleTilings

end

/-! Select the literal normal window for a collector slot. A terminal that
retains its original endpoint margins lies in the central slab, including
when it meets an outer wall in its own normal direction. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



namespace SelectedLiteralPhaseWindow

variable {M : ℕ+} {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}



theorem ordered (W : SelectedLiteralPhaseWindow A r pad) : W.start ≤ W.finish := by
  unfold finish
  omega







end SelectedLiteralPhaseWindow
end ContinuousRectangleTilings

end

/-! One early period and minimum work for all three possible normals
of a single moved channel. -/

set_option autoImplicit false
set_option maxHeartbeats 9600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem TwoAxisCondition.exists_uniformSingleMovePhase_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
    ∀ bound : ℕ, ∃ gap depth mesh : Fin 3 → ℕ, (∀ i, 0 < mesh i) ∧
    ∀ {r : CollectorPhaseGroup M} {pad : ℕ}
      (A : HalfOpenLatticeBox 3) (window : SelectedLiteralPhaseWindow A r pad)
      (time : ℤ) (height : ℕ) (source : PeriodicMovieClip M movie)
      (shift : Site 3) (before after : ℕ)
      {ι ρ : Type} (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
      (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3) (physical raw : Finset (Site 3)),
    let target := movie.succAbove r.1
    let base := projectedLatticeBox (extrudedBox movie time height A) target
    let e := phaseMovieFirstEquiv movie r.1
    let L := source.atFace time before
    let R := (source.translateFootprint shift).atFace (time + (height : ℤ) - (after : ℤ)) after
    let clip (p : Bool) := if p then R else L
    let middle := I.biUnion fun p => (W p).finsetCells
    let padded := J.biUnion fun p => (E p).finsetCells
    let wrapper := phaseCapCells A r.1 window.start window.finish ∪ middle
    let z (k : ℕ) := window.start + ((k * (M : ℕ) : ℕ) : ℤ)
    let lateral (B : HalfOpenLatticeBox 3) := (projectedLatticeBox (extrudedBox movie time height B) target).finsetCells
    let activeW (k : ℕ) := I.filter fun p => (W p).lower r.1 ≤ z k ∧ z k + (M : ℤ) ≤ (W p).upper r.1
    let activeE (k : ℕ) := J.filter fun p => (E p).lower r.1 ≤ z k ∧ z k + (M : ℤ) ≤ (E p).upper r.1
    let stationary (k : ℕ) := ((activeW k).biUnion fun p => lateral (W p)) ∪ (activeE k).biUnion (fun p => lateral (E p))
    let active (k : ℕ) := source.normalStart ≤ z k ∧ z k < source.normalStart + (source.normalLength : ℤ)
    let input := (projectedLatticeBox L.box target).reindex e
    let output := (projectedLatticeBox R.box target).reindex e
    (M : ℕ) ∣ height → (∀ j, A.lower j ≤ A.upper j) →
    source.phaseGroup = r → (∀ j, (M : ℤ) ∣ shift j) → shift source.normal = 0 →
    (M : ℕ) ∣ before + after → before + after ≤ height →
    (∀ p : Bool, (clip p).footprint.IsNestedIn A) →
    (∀ p : Bool, (clip p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ))) →
    (∀ p : Bool, Disjoint (clip p).footprint.finsetCells middle ∧ Disjoint (clip p).footprint.finsetCells padded) →
    (∀ p ∈ I, (W p).IsNestedIn (A.axisSlab r.1 window.start window.finish) ∧
      (W p).lower r.1 ≡ window.start [ZMOD (M : ℤ)] ∧ (W p).upper r.1 ≡ window.start [ZMOD (M : ℤ)]) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) middle = 0 →
    physical ⊆ wrapper → physical ⊆ A.finsetCells →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    Disjoint physical padded →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      max window.start ((E p).lower r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      min window.finish ((E p).upper r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      ∃ j ≠ r.1, (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
    ((J : Set ρ).PairwiseDisjoint fun p => (E p).finsetCells) → Disjoint middle padded →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) ((wrapper \ physical) \ padded) →
    raw ⊆ padded → FiniteRegionTiling P (extrudedRegion movie time height (padded \ raw)) →
    (∀ k < window.n, Nonempty (SingleMoveBlockGeometry minimum bound (gap r.1) (depth r.1) (mesh r.1) time height
      (reindexRegion e (base.finsetCells \ stationary k)) input output (active k))) →
    FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \ (L.movieCells ∪ R.movieCells)) := by
  classical
  choose threshold hThreshold build using fun axis => hP.exists_singleMovePhase_four movie axis
  let axes := (Finset.univ : Finset (Fin 3))
  let D := axes.sup threshold
  have hD (i : Fin 3) : threshold i ≤ D := Finset.le_sup (Finset.mem_univ i)
  refine ⟨D, (hThreshold 0).trans_le (hD 0), ?_⟩
  intro M hM hBig
  choose min hMin build using fun axis => build axis M hM ((hD axis).trans hBig)
  let minimum := axes.sup min
  have hMinimum (i : Fin 3) : min i ≤ minimum := Finset.le_sup (Finset.mem_univ i)
  refine ⟨minimum, (hMin 0).trans_le (hMinimum 0), fun bound => ?_⟩
  choose gap depth mesh hMesh solve using fun axis => build axis bound
  refine ⟨gap, depth, mesh, hMesh, ?_⟩
  intro r pad A window time height source shift before after ι ρ I W J E physical raw
    target base e L R clip middle padded wrapper z lateral activeW activeE stationary active input output
    hHeight hOrder hSource hShift hKeep hPeriod hEnds hNest hWall hAvoid hW hWQ hPhy hPhyA hCharge
    hPhySep hE hPairs hMid hWrap hRaw hShell hGeometry
  exact solve r.1 rfl A window time height source shift before after I W J E physical raw
    hHeight hOrder hSource hShift hKeep hPeriod hEnds hNest hWall hAvoid hW hWQ hPhy hPhyA hCharge
    hPhySep hE hPairs hMid hWrap hRaw hShell
    (fun k hk => by
      obtain ⟨G⟩ := hGeometry k hk
      exact ⟨G.weakenMinimum (hMinimum r.1)⟩)

end ContinuousRectangleTilings

end

/-! Select the uniform numerical solver and construct every actual block
certificate internally. True one-unit physical separation supplies all
source and continuing disjointness. The literal Qmovie cap and middle
filling remains the separately constructed geometric interface. -/

set_option autoImplicit false
set_option maxHeartbeats 10500000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

theorem TwoAxisCondition.exists_actualSingleMovePhase_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
    ∀ bound : ℕ, ∃ gap depth mesh : Fin 3 → ℕ, (∀ i, 0 < mesh i) ∧
    ∀ {r : CollectorPhaseGroup M} {pad : ℕ}
      (A : HalfOpenLatticeBox 3) (window : SelectedLiteralPhaseWindow A r pad)
      (time : ℤ) (height : ℕ) (source : PeriodicMovieClip M movie)
      (shift : Site 3) (before after gridMesh : ℕ) (gridPhase : Site 2)
      {ι ρ : Type} (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
      (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3) (physical raw : Finset (Site 3)),
    let e := phaseMovieFirstEquiv movie r.1
    let L := source.atFace time before
    let R := (source.translateFootprint shift).atFace (time + (height : ℤ) - (after : ℤ)) after
    let clip (p : Bool) := if p then R else L
    let middle := I.biUnion fun p => (W p).finsetCells
    let padded := J.biUnion fun p => (E p).finsetCells
    let wrapper := phaseCapCells A r.1 window.start window.finish ∪ middle
    let z (k : ℕ) := window.start + ((k * (M : ℕ) : ℕ) : ℤ)
    let activeW (k : ℕ) := I.filter fun p => (W p).lower r.1 ≤ z k ∧ z k + (M : ℤ) ≤ (W p).upper r.1
    let f := phaseLateralEquiv movie r.1 e (phaseMovieFirstEquiv_spec movie r.1)
    let plane := phaseLateralBox A r.1 f
    let cuts := fun j => wallTrimmedGridCuts (plane.lower j) (plane.upper j) (gridPhase j) gridMesh
    let ambient := tailPrismBox time height plane
    let native := fun p => tailPrismBox time height (phaseLateralBox (W p) r.1 f)
    let foreign := fun p => tailPrismBox time height (phaseLateralBox (E p) r.1 f)
    let sourceFoot := fun b : Bool => if b then source.footprint.translate shift else source.footprint
    (M : ℕ) ∣ height → (∀ j, A.lower j ≤ A.upper j) →
    source.phaseGroup = r → (∀ j, (M : ℤ) ∣ shift j) → shift source.normal = 0 →
    (M : ℕ) ∣ before + after →
    (∀ p : Bool, (clip p).footprint.IsNestedIn A) →
    (∀ p : Bool, (clip p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ))) →
    (∀ p ∈ I, (W p).IsNestedIn (A.axisSlab r.1 window.start window.finish) ∧
      (W p).lower r.1 ≡ window.start [ZMOD (M : ℤ)] ∧ (W p).upper r.1 ≡ window.start [ZMOD (M : ℤ)]) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) middle = 0 →
    physical ⊆ wrapper → physical ⊆ A.finsetCells →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    Disjoint physical padded →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      max window.start ((E p).lower r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      min window.finish ((E p).upper r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      ∃ j ≠ r.1, (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) ((wrapper \ physical) \ padded) →
    raw ⊆ padded → FiniteRegionTiling P (extrudedRegion movie time height (padded \ raw)) →
    (mesh r.1 ≤ gridMesh) → (mesh r.1 ≤ height) →
    (before + after + gap r.1 ≤ height) →
    (minimum ≤ before ∧ before ≤ bound) → (minimum ≤ after ∧ after ≤ bound) →
    (∀ j ≠ source.normal, (minimum : ℤ) ≤ source.footprint.upper j - source.footprint.lower j ∧
      source.footprint.upper j - source.footprint.lower j ≤ (bound : ℤ)) →
    (∀ j ≠ source.normal, A.lower j + (depth r.1 : ℤ) ≤ source.footprint.lower j ∧
      source.footprint.upper j + (depth r.1 : ℤ) ≤ A.upper j) →
    (∀ j ≠ source.normal, A.lower j + (depth r.1 : ℤ) ≤ (source.footprint.translate shift).lower j ∧
      (source.footprint.translate shift).upper j + (depth r.1 : ℤ) ≤ A.upper j) →
    (∀ j, (gridMesh : ℤ) ≤ plane.upper j - plane.lower j) →
    (∀ p ∈ I, ∀ j, (phaseLateralBox (W p) r.1 f).lower j ∈ cuts j ∧ (phaseLateralBox (W p) r.1 f).upper j ∈ cuts j) →
    (∀ p ∈ J, ∀ j, (phaseLateralBox (E p) r.1 f).lower j ∈ cuts j ∧ (phaseLateralBox (E p) r.1 f).upper j ∈ cuts j) →
    (∀ b j q, q ∈ cuts j → q ≤ (phaseLateralBox (sourceFoot b) r.1 f).lower j - (depth r.1 : ℤ) ∨
      (phaseLateralBox (sourceFoot b) r.1 f).upper j + (depth r.1 : ℤ) ≤ q) →
    (∀ b p, p ∈ I → (sourceFoot b).SeparatedBy (W p) 1) →
    (∀ b p, p ∈ J → (sourceFoot b).SeparatedBy (E p) 1) →
    (∀ k < window.n, RegionPathConnected LatticeUnitAdjacent
      (ambient.cells \ (((activeW k).biUnion fun p => (native p).finsetCells) : Set (Site 3)))) →
    (∀ k < window.n, (ambient.finsetCells \ (activeW k).biUnion (fun p => (native p).finsetCells)).Nonempty) →
    (∀ p ∈ J, (foreign p).IsNestedIn ambient ∧ (∀ j, (foreign p).lower j < (foreign p).upper j) ∧
      ProjectedRodExterior.NonspanningTwo ambient (foreign p)) →
    ((J : Set ρ).Pairwise fun p q => (E p).SeparatedBy (E q) 1) →
    (∀ p ∈ J, ∀ q ∈ I, (E p).SeparatedBy (W q) 1) →
    FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \ (L.movieCells ∪ R.movieCells)) := by
  obtain ⟨D, hD, select⟩ := hP.exists_uniformSingleMovePhase_four movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  obtain ⟨minimum, hMinimum, select⟩ := select M hM hDM
  refine ⟨minimum, hMinimum, ?_⟩
  intro bound
  obtain ⟨gap, depth, mesh, hMesh, solve⟩ := select bound
  refine ⟨gap, depth, mesh, hMesh, ?_⟩
  intro r pad A window time height source shift before after gridMesh gridPhase ι ρ I W J E physical raw
    e L R clip middle padded wrapper z activeW
    f plane cuts ambient native foreign sourceFoot
    hPeriod hOrder hSource hShift hKeep hEndsPeriod hNest hWall hW hWQ hPhy hPhyA hCharge hPhySep hE hWrap hRaw hShell
    hMeshGrid hHeight hTime hBefore hAfter hWidth hMargin hMoved hSpan hWGrid hEGrid hCutAvoid hSourceW hSourceE
    hNativePath hNativeNE hForeign hPair hClear
  have read (b : Bool) : (clip b).footprint = sourceFoot b := by cases b <;> rfl
  have hSourceNest (b : Bool) : (sourceFoot b).IsNestedIn A := by rw [← read b]; exact hNest b
  have hSW (b : Bool) (p : ι) (hp : p ∈ I) : Disjoint (sourceFoot b).finsetCells (W p).finsetCells :=
    (hSourceW b p hp).disjoint_finsetCells (by omega)
  have hSE (b : Bool) (p : ρ) (hp : p ∈ J) : Disjoint (sourceFoot b).finsetCells (E p).finsetCells :=
    (hSourceE b p hp).disjoint_finsetCells (by omega)
  have hAvoid (b : Bool) : Disjoint (clip b).footprint.finsetCells middle ∧ Disjoint (clip b).footprint.finsetCells padded := by
    rw [read b]
    constructor
    · apply Finset.disjoint_left.mpr
      intro u hs hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.disjoint_left.mp (hSW b p hp) hs hu
    · apply Finset.disjoint_left.mpr
      intro u hs hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.disjoint_left.mp (hSE b p hp) hs hu
  have hPairs : (J : Set ρ).PairwiseDisjoint fun p => (E p).finsetCells :=
    fun p hp q hq hne => (hPair hp hq hne).disjoint_finsetCells (by omega)
  have hMid : Disjoint middle padded := by
    apply Finset.disjoint_left.mpr
    intro u hw he
    obtain ⟨w, hw, huW⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨p, hp, huE⟩ := Finset.mem_biUnion.mp he
    exact Finset.disjoint_left.mp ((hClear p hp w hw).disjoint_finsetCells (by omega)) huE huW
  have hData := SelectedLiteralPhaseWindow.singleMove_actualBlockGeometry A window source shift hSource
    time height before after minimum bound (gap r.1) (depth r.1) (mesh r.1) gridMesh
    hMinimum (hMesh r.1) hMeshGrid hHeight hTime hBefore hAfter hWidth hMargin hMoved hKeep gridPhase I W J E
    hSpan hWGrid hEGrid hCutAvoid hSourceNest hSW hSE hNativePath hNativeNE hForeign hPair hClear
  exact solve A window time height source shift before after I W J E physical raw
    hPeriod hOrder hSource hShift hKeep hEndsPeriod (by omega) hNest hWall hAvoid hW hWQ hPhy hPhyA hCharge
    hPhySep hE hPairs hMid hWrap hRaw hShell hData

end ContinuousRectangleTilings

end

/-! Choose the same literal grid in the original base coordinates and
the projected movie-first chart. Its phase is fixed by the two original
terminal windows before any stationary catalogue is chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 5200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem exists_singleMove_originalBaseGrid
    (period gridMesh bound depth : ℕ) (hPeriod : 0 < period)
    (hGrid : twoWindowGridPhaseWidth period bound depth ≤ gridMesh)
    (movie : Fin 4) (axis : Fin 3) (A source destination : HalfOpenLatticeBox 3)
    (residue : Site 3)
    (hSpan : ∀ j ≠ axis, (gridMesh : ℤ) ≤ A.upper j - A.lower j)
    (hWidth : ∀ b : Bool, let R := if b then destination else source
      ∀ j ≠ axis, R.upper j - R.lower j ≤ (bound : ℤ))
    (hWalls : ∀ b : Bool, let R := if b then destination else source
      ∀ j ≠ axis, A.lower j + (depth : ℤ) ≤ R.lower j ∧ R.upper j + (depth : ℤ) ≤ A.upper j) :
    let e := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis e (phaseMovieFirstEquiv_spec movie axis)
    let B := phaseLateralBox A axis f
    ∃ planePhase : Site 2, ∃ basePhase : Site 3,
      (∀ j : Fin 2, basePhase (axis.succAbove (f j)) = planePhase j) ∧
      (∀ j ≠ axis, 0 ≤ basePhase j ∧ basePhase j < (gridMesh : ℤ) ∧
        basePhase j ≡ residue j [ZMOD (period : ℤ)]) ∧
      (∀ b : Bool, let R := if b then destination else source
        ∀ j ≠ axis, ∀ cut, cut ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) gridMesh →
          cut ≤ R.lower j - (depth : ℤ) ∨ R.upper j + (depth : ℤ) ≤ cut) ∧
      (∀ X : HalfOpenLatticeBox 3, ∀ j : Fin 2,
        let k := axis.succAbove (f j)
        let cuts := wallTrimmedGridCuts (B.lower j) (B.upper j) (planePhase j) gridMesh
        ((phaseLateralBox X axis f).lower j ∈ cuts ↔
          X.lower k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (basePhase k) gridMesh) ∧
        ((phaseLateralBox X axis f).upper j ∈ cuts ↔
          X.upper k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (basePhase k) gridMesh)) := by
  intro e f B
  let R (b : Bool) := if b then destination else source
  let windows (b : Bool) := phaseLateralBox (R b) axis f
  let τ (j : Fin 2) := residue (axis.succAbove (f j))
  obtain ⟨phase, hPhase, _, _, hAvoid⟩ := exists_sharedWindowPlaneGrid period gridMesh bound depth hPeriod hGrid
    B windows τ (fun j => hSpan _ (Fin.succAbove_ne _ _))
    (fun b j => hWidth b _ (Fin.succAbove_ne _ _))
    (fun b j => hWalls b _ (Fin.succAbove_ne _ _))
  let base := Fin.insertNth (α := fun _ : Fin 3 => ℤ) axis 0 (fun j => phase (f.symm j))
  have hBase (j : Fin 2) : base (axis.succAbove (f j)) = phase j := by
    simp only [base, Fin.insertNth_apply_succAbove, Equiv.symm_apply_apply]
  refine ⟨phase, base, hBase, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    let l := f.symm k
    have h := hPhase l
    have he : f l = k := f.apply_symm_apply k
    change 0 ≤ phase l ∧ phase l < (gridMesh : ℤ) ∧ phase l ≡ residue (axis.succAbove (f l)) [ZMOD (period : ℤ)] at h
    have eq := hBase l
    rw [he] at h eq
    rw [eq]
    exact h
  · intro b U j hj cut h
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    let l := f.symm k
    have he : f l = k := f.apply_symm_apply k
    have hg := hBase l
    rw [he] at hg
    rw [hg] at h
    have h' : cut ∈ wallTrimmedGridCuts (B.lower l) (B.upper l) (phase l) gridMesh := by
      change cut ∈ wallTrimmedGridCuts (A.lower (axis.succAbove (f l))) (A.upper (axis.succAbove (f l)))
        (phase l) gridMesh
      rw [he]
      exact h
    have read := hAvoid b l cut h'
    change cut ≤ (R b).lower (axis.succAbove (f l)) - (depth : ℤ) ∨
      (R b).upper (axis.succAbove (f l)) + (depth : ℤ) ≤ cut at read
    rw [he] at read
    exact read
  · intro X j k cuts
    have hg : base k = phase j := hBase j
    rw [hg]
    exact ⟨Iff.rfl, Iff.rfl⟩

end ContinuousRectangleTilings

end

/-! Choose one count-independent periodic mesh, then the actual source
phase, then the native geometry and the positive stationary enlargement.
The literal E-minus-raw shell is constructed, never a caller callback. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

theorem exists_commonPeriodicSingleMoveGrid (period bound : ℕ) (hPeriod : 0 < period)
    (mesh depth : Fin 3 → ℕ) :
    ∃ gridMesh : ℕ, 0 < gridMesh ∧ period ∣ gridMesh ∧
      ∀ i, mesh i ≤ gridMesh ∧ twoWindowGridPhaseWidth period bound (depth i) ≤ gridMesh := by
  let need := (Finset.univ.sup mesh) +
    (Finset.univ.sup fun i : Fin 3 => twoWindowGridPhaseWidth period bound (depth i)) + 1
  let gridMesh := period * need
  have hNeed : 0 < need := by dsimp only [need]; omega
  have hGrowth : need ≤ gridMesh := by
    have h := Nat.mul_le_mul_right need (show 1 ≤ period from hPeriod)
    simpa only [one_mul] using h
  refine ⟨gridMesh, Nat.mul_pos hPeriod hNeed, dvd_mul_right _ _, ?_⟩
  intro i
  have hm := Finset.le_sup (f := mesh) (Finset.mem_univ i)
  have hd := Finset.le_sup (f := fun i : Fin 3 => twoWindowGridPhaseWidth period bound (depth i)) (Finset.mem_univ i)
  change twoWindowGridPhaseWidth period bound (depth i) ≤
    Finset.univ.sup (fun i : Fin 3 => twoWindowGridPhaseWidth period bound (depth i)) at hd
  dsimp only [need] at hGrowth
  exact ⟨by omega, by omega⟩

theorem TwoAxisCondition.exists_uniform_sourcePhasedFixedMeshContinuingFamily_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ mesh : ℕ, 0 < mesh → (M : ℕ) ∣ mesh →
    ∀ (A source destination : HalfOpenLatticeBox 3) (movie : Fin 4) (target : Fin 3)
      (residue : Site 3) (time : ℤ) (height : ℕ) (start finish phase : ℤ)
      (bound sourceBound depth : ℕ),
    twoWindowGridPhaseWidth M sourceBound depth ≤ mesh →
    (∀ j ≠ target, (mesh : ℤ) ≤ A.upper j - A.lower j) →
    (∀ b : Bool, let R := if b then destination else source
      ∀ j ≠ target, R.upper j - R.lower j ≤ (sourceBound : ℤ)) →
    (∀ b : Bool, let R := if b then destination else source
      ∀ j ≠ target, A.lower j + (depth : ℤ) ≤ R.lower j ∧ R.upper j + (depth : ℤ) ≤ A.upper j) →
    let e := phaseMovieFirstEquiv movie target
    let f := phaseLateralEquiv movie target e (phaseMovieFirstEquiv_spec movie target)
    let plane := phaseLateralBox A target f
    ∃ planePhase : Site 2, ∃ basePhase : Site 3,
      (∀ j : Fin 2, basePhase (target.succAbove (f j)) = planePhase j) ∧
      (∀ j ≠ target, 0 ≤ basePhase j ∧ basePhase j < (mesh : ℤ) ∧
        basePhase j ≡ residue j [ZMOD (M : ℤ)]) ∧
      (∀ b : Bool, let R := if b then destination else source
        ∀ j ≠ target, ∀ cut, cut ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) mesh →
          cut ≤ R.lower j - (depth : ℤ) ∨ R.upper j + (depth : ℤ) ≤ cut) ∧
      (∀ X : HalfOpenLatticeBox 3, ∀ j : Fin 2,
        let k := target.succAbove (f j)
        let cuts := wallTrimmedGridCuts (plane.lower j) (plane.upper j) (planePhase j) mesh
        ((phaseLateralBox X target f).lower j ∈ cuts ↔
          X.lower k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (basePhase k) mesh) ∧
        ((phaseLateralBox X target f).upper j ∈ cuts ↔
          X.upper k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (basePhase k) mesh)) ∧
    let growth := C + 2 * mesh
    ∀ {ι κ : Type} (I : Finset ι) (R : ι → HalfOpenLatticeBox 3) (own helper : ι → Fin 3)
      (J : Finset κ) (native : κ → HalfOpenLatticeBox 3),
    C ≤ height → (M : ℕ) ∣ height →
    A.lower target ≤ start → finish ≤ A.upper target → start ≤ finish →
    start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
    (∀ p ∈ I, (R p).IsNestedIn A) →
    (∀ p ∈ I, ∀ j, (C : ℤ) ≤ (R p).upper j - (R p).lower j) →
    (∀ p ∈ I, (M : ℤ) ∣ (R p).upper (own p) - (R p).lower (own p)) →
    (∀ p ∈ I, ∀ j ≠ own p, (R p).upper j - (R p).lower j ≤ (bound : ℤ)) →
    (∀ p ∈ I, helper p ≠ own p ∧ helper p ≠ target ∧
      A.lower (helper p) < (R p).lower (helper p) ∧ (R p).upper (helper p) < A.upper (helper p)) →
    (∀ p ∈ I, ∀ j ≠ target, A.lower j < (R p).lower j ∨ (R p).upper j < A.upper j) →
    (∀ p ∈ I, ∀ j ≠ target,
      ((R p).lower j = A.lower j ∨ ((C + 3 * mesh : ℕ) : ℤ) ≤ (R p).lower j - A.lower j) ∧
      ((R p).upper j = A.upper j ∨ ((C + 3 * mesh : ℕ) : ℤ) ≤ A.upper j - (R p).upper j)) →
    (∀ p ∈ I, (R p).lower target < finish ∧ start < (R p).upper target) →
    (∀ p ∈ I, (R p).lower target ≤ start ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ (R p).lower target - start) →
    (∀ p ∈ I, finish ≤ (R p).upper target ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ finish - (R p).upper target) →
    ((I : Set ι).Pairwise fun p q => (R p).SeparatedBy (R q) ((1 + growth + growth : ℕ) : ℤ)) →
    (∀ p ∈ I, (R p).SeparatedBy source ((1 + growth : ℕ) : ℤ) ∧
      (R p).SeparatedBy destination ((1 + growth : ℕ) : ℤ)) →
    (∀ p ∈ I, ∀ q ∈ J, (R p).SeparatedBy (native q) ((1 + growth : ℕ) : ℤ)) →
    ∃ E : ι → HalfOpenLatticeBox 3,
      (∀ p ∈ I, (R p).IsNestedIn (E p) ∧ (E p).IsNestedIn A ∧
        max start ((E p).lower target) ≡ phase [ZMOD (M : ℤ)] ∧
        min finish ((E p).upper target) ≡ phase [ZMOD (M : ℤ)] ∧
        ((E p).lower target < start → (E p).lower target = (R p).lower target) ∧
        (finish < (E p).upper target → (E p).upper target = (R p).upper target) ∧
        (M : ℤ) ∣ (E p).upper (helper p) - (E p).lower (helper p)) ∧
      (∀ p ∈ I, ∀ j ≠ target,
        (E p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) mesh ∧
        (E p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) mesh ∧
        (A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) ∧
      (∀ p ∈ I, ProjectedRodExterior.NonspanningTwo A (E p)) ∧
      (∀ p ∈ I, ∀ j,
        (R p).lower j - (E p).lower j < (growth : ℤ) ∧ (E p).upper j - (R p).upper j < (growth : ℤ)) ∧
      (∀ p ∈ I, ∀ j ≠ own p, (E p).upper j - (E p).lower j ≤ ((bound + growth + growth : ℕ) : ℤ)) ∧
      ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) (1 : ℤ)) ∧
      (∀ p ∈ I, (E p).SeparatedBy source (1 : ℤ) ∧ (E p).SeparatedBy destination (1 : ℤ)) ∧
      (∀ p ∈ I, ∀ q ∈ J, (E p).SeparatedBy (native q) (1 : ℤ)) ∧
      (I.biUnion fun p => (R p).finsetCells) ⊆ (I.biUnion fun p => (E p).finsetCells) ∧
      FiniteRegionTiling P (extrudedRegion movie time height
        ((I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (R p).finsetCells))) := by
  obtain ⟨C, hC, build⟩ := hP.exists_uniform_fixedMeshStationaryFamily_four
  refine ⟨C, hC, ?_⟩
  intro M hM mesh hMesh hMP A source destination movie target residue time height start finish phase bound sourceBound depth
    hGrid hSpan hWidth hWalls e f plane
  obtain ⟨planePhase, basePhase, hBase, hPhase, hAvoid, hRead⟩ := exists_singleMove_originalBaseGrid
    M mesh sourceBound depth M.pos hGrid movie target A source destination residue hSpan hWidth hWalls
  refine ⟨planePhase, basePhase, hBase, hPhase, hAvoid, hRead, ?_⟩
  exact build M hM mesh hMesh hMP A source destination movie target basePhase time height start finish phase bound 1 1 1



end ContinuousRectangleTilings

end

/-! The actual rounded family is ready for the movie-first unary move.
Original source-to-grid correspondence transfers the literal endpoints;
positive widths come from nesting the unchanged raw rods. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem constructedContinuingPlane_geometry {ι : Type}
    (minimum height : ℕ) (hMinimum : 0 < minimum) (hHeight : minimum ≤ height)
    (time : ℤ) (A : HalfOpenLatticeBox 3) (axis : Fin 3) (f : Fin 2 ≃ Fin 2)
    (I : Finset ι) (raw E : ι → HalfOpenLatticeBox 3)
    (hRaw : ∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (raw p).upper j - (raw p).lower j)
    (hInner : ∀ p ∈ I, (raw p).IsNestedIn (E p))
    (hOuter : ∀ p ∈ I, (E p).IsNestedIn A)
    (hNonspan : ∀ p ∈ I, ∀ j ≠ axis, A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j) :
    ∀ p ∈ I,
      let ambient := tailPrismBox time height (phaseLateralBox A axis f)
      let plate := tailPrismBox time height (phaseLateralBox (E p) axis f)
      plate.IsNestedIn ambient ∧ (∀ j, plate.lower j < plate.upper j) ∧
        ProjectedRodExterior.NonspanningTwo ambient plate := by
  intro p hp ambient plate
  have hH : (0 : ℤ) < height := Int.natCast_pos.mpr (hMinimum.trans_le hHeight)
  have hEPos (j : Fin 3) : (E p).lower j < (E p).upper j := by
    have h := hInner p hp j
    have hw := hRaw p hp j
    have hm := Int.natCast_pos.mpr hMinimum
    omega
  refine ⟨?_, ?_, ⟨1, 2, by decide, hNonspan p hp _ (Fin.succAbove_ne _ _), hNonspan p hp _ (Fin.succAbove_ne _ _)⟩⟩
  · intro j
    refine Fin.cases ?_ (fun k => hOuter p hp (axis.succAbove (f k))) j
    change time ≤ time ∧ time ≤ time + (height : ℤ) ∧ time + (height : ℤ) ≤ time + (height : ℤ)
    omega
  · intro j
    refine Fin.cases ?_ (fun k => hEPos (axis.succAbove (f k))) j
    change time < time + (height : ℤ)
    omega

theorem originalGrid_projectedEndpoints {ι : Type}
    (A : HalfOpenLatticeBox 3) (axis : Fin 3) (f : Fin 2 ≃ Fin 2)
    (mesh : ℕ) (basePhase : Site 3) (planePhase : Site 2)
    (hPhase : ∀ j : Fin 2, basePhase (axis.succAbove (f j)) = planePhase j)
    (I : Finset ι) (E : ι → HalfOpenLatticeBox 3)
    (hGrid : ∀ p ∈ I, ∀ j ≠ axis,
      (E p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) mesh ∧
      (E p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) mesh) :
    ∀ p ∈ I, ∀ j : Fin 2,
      (phaseLateralBox (E p) axis f).lower j ∈ wallTrimmedGridCuts
        ((phaseLateralBox A axis f).lower j) ((phaseLateralBox A axis f).upper j) (planePhase j) mesh ∧
      (phaseLateralBox (E p) axis f).upper j ∈ wallTrimmedGridCuts
        ((phaseLateralBox A axis f).lower j) ((phaseLateralBox A axis f).upper j) (planePhase j) mesh := by
  intro p hp j
  have h := hGrid p hp (axis.succAbove (f j)) (Fin.succAbove_ne _ _)
  rw [hPhase j] at h
  exact h

theorem originalGrid_projectedWindowAvoidance
    (A source destination : HalfOpenLatticeBox 3) (axis : Fin 3) (f : Fin 2 ≃ Fin 2)
    (mesh depth : ℕ) (basePhase : Site 3) (planePhase : Site 2)
    (hPhase : ∀ j : Fin 2, basePhase (axis.succAbove (f j)) = planePhase j)
    (hAvoid : ∀ b : Bool, let R := if b then destination else source
      ∀ j ≠ axis, ∀ q, q ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) mesh →
        q ≤ R.lower j - (depth : ℤ) ∨ R.upper j + (depth : ℤ) ≤ q) :
    ∀ b : Bool, let R := if b then destination else source
      ∀ j : Fin 2, ∀ q, q ∈ wallTrimmedGridCuts
        ((phaseLateralBox A axis f).lower j) ((phaseLateralBox A axis f).upper j) (planePhase j) mesh →
        q ≤ (phaseLateralBox R axis f).lower j - (depth : ℤ) ∨
          (phaseLateralBox R axis f).upper j + (depth : ℤ) ≤ q := by
  intro b R j q hq
  apply hAvoid b (axis.succAbove (f j)) (Fin.succAbove_ne _ _) q
  rw [hPhase j]
  exact hq

end ContinuousRectangleTilings

end

/-! Choose the actual padded continuing rods before constructing the
native wrapper. The same rods are used in the final unary move. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_constructedPositiveSingleMove_withReservedContinuingCutoff_four_p2mProof_0d1f767a90f0 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum C : ℕ, 0 < minimum ∧ 0 < C ∧ C ≤ (M : ℕ) ∧
    ∀ bound rawBound : ℕ, ∃ gap depth mesh : Fin 3 → ℕ, ∃ gridMesh : ℕ,
    (∀ i, 0 < mesh i) ∧ 0 < gridMesh ∧ (M : ℕ) ∣ gridMesh ∧
    (∀ i, mesh i ≤ gridMesh ∧ twoWindowGridPhaseWidth M bound (depth i) ≤ gridMesh) ∧
    ∀ {r : CollectorPhaseGroup M} {pad : ℕ} (A : HalfOpenLatticeBox 3)
      (window : SelectedLiteralPhaseWindow A r pad) (time : ℤ) (height : ℕ)
      (source : PeriodicMovieClip M movie) (shift : Site 3) (before after : ℕ) (residue : Site 3),
    let axis := r.1
    let sourceFoot := fun b : Bool => if b then source.footprint.translate shift else source.footprint
    let L := source.atFace time before
    let R := (source.translateFootprint shift).atFace (time + (height : ℤ) - (after : ℤ)) after
    let clip := fun b : Bool => if b then R else L
    let e := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis e (phaseMovieFirstEquiv_spec movie axis)
    let plane := phaseLateralBox A axis f
    C ≤ height → mesh axis ≤ height → (M : ℕ) ∣ height →
    (∀ j, A.lower j ≤ A.upper j) → source.phaseGroup = r →
    (∀ j, (M : ℤ) ∣ shift j) → shift source.normal = 0 → (M : ℕ) ∣ before + after →
    before + after + gap axis ≤ height →
    (minimum ≤ before ∧ before ≤ bound) → (minimum ≤ after ∧ after ≤ bound) →
    (∀ j ≠ source.normal, (minimum : ℤ) ≤ source.footprint.upper j - source.footprint.lower j ∧
      source.footprint.upper j - source.footprint.lower j ≤ (bound : ℤ)) →
    (∀ j ≠ source.normal, A.lower j + (depth axis : ℤ) ≤ source.footprint.lower j ∧
      source.footprint.upper j + (depth axis : ℤ) ≤ A.upper j) →
    (∀ j ≠ source.normal, A.lower j + (depth axis : ℤ) ≤ (source.footprint.translate shift).lower j ∧
      (source.footprint.translate shift).upper j + (depth axis : ℤ) ≤ A.upper j) →
    (∀ b, (sourceFoot b).IsNestedIn A) →
    (∀ b, (clip b).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ))) →
    (∀ j ≠ axis, (gridMesh : ℤ) ≤ A.upper j - A.lower j) →
    ∃ planePhase : Site 2, ∃ basePhase : Site 3,
    (∀ j : Fin 2, basePhase (axis.succAbove (f j)) = planePhase j) ∧
    (∀ j ≠ axis, 0 ≤ basePhase j ∧ basePhase j < (gridMesh : ℤ) ∧ basePhase j ≡ residue j [ZMOD (M : ℤ)]) ∧
    (∀ b : Bool, ∀ j ≠ axis, ∀ cut,
      cut ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) gridMesh →
      cut ≤ (sourceFoot b).lower j - (depth axis : ℤ) ∨ (sourceFoot b).upper j + (depth axis : ℤ) ≤ cut) ∧
    let growth := C + 2 * gridMesh
    ∀ {ρ : Type} (J : Finset ρ) (rawRod : ρ → HalfOpenLatticeBox 3) (own helper : ρ → Fin 3),
    let raw := J.biUnion fun p => (rawRod p).finsetCells
    (∀ p ∈ J, (rawRod p).IsNestedIn A) →
    (∀ p ∈ J, ∀ j, (C : ℤ) ≤ (rawRod p).upper j - (rawRod p).lower j) →
    (∀ p ∈ J, (M : ℤ) ∣ (rawRod p).upper (own p) - (rawRod p).lower (own p)) →
    (∀ p ∈ J, ∀ j ≠ own p, (rawRod p).upper j - (rawRod p).lower j ≤ (rawBound : ℤ)) →
    (∀ p ∈ J, helper p ≠ own p ∧ helper p ≠ axis ∧
      A.lower (helper p) < (rawRod p).lower (helper p) ∧ (rawRod p).upper (helper p) < A.upper (helper p)) →
    (∀ p ∈ J, ∀ j ≠ axis, A.lower j < (rawRod p).lower j ∨ (rawRod p).upper j < A.upper j) →
    (∀ p ∈ J, ∀ j ≠ axis,
      ((rawRod p).lower j = A.lower j ∨ ((C + 3 * gridMesh : ℕ) : ℤ) ≤ (rawRod p).lower j - A.lower j) ∧
      ((rawRod p).upper j = A.upper j ∨ ((C + 3 * gridMesh : ℕ) : ℤ) ≤ A.upper j - (rawRod p).upper j)) →
    (∀ p ∈ J, (rawRod p).lower axis < window.finish ∧ window.start < (rawRod p).upper axis) →
    (∀ p ∈ J, (rawRod p).lower axis ≤ window.start ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ (rawRod p).lower axis - window.start) →
    (∀ p ∈ J, window.finish ≤ (rawRod p).upper axis ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ window.finish - (rawRod p).upper axis) →
    ((J : Set ρ).Pairwise fun p q => (rawRod p).SeparatedBy (rawRod q) ((1 + growth + growth : ℕ) : ℤ)) →
    (∀ p ∈ J, (rawRod p).SeparatedBy source.footprint ((1 + growth : ℕ) : ℤ) ∧
      (rawRod p).SeparatedBy (source.footprint.translate shift) ((1 + growth : ℕ) : ℤ)) →
    ∃ E : ρ → HalfOpenLatticeBox 3,
      (∀ p ∈ J, (rawRod p).IsNestedIn (E p) ∧ (E p).IsNestedIn A ∧
        max window.start ((E p).lower axis) ≡ window.start [ZMOD (M : ℤ)] ∧
        min window.finish ((E p).upper axis) ≡ window.start [ZMOD (M : ℤ)] ∧
        ((E p).lower axis < window.start → (E p).lower axis = (rawRod p).lower axis) ∧
        (window.finish < (E p).upper axis → (E p).upper axis = (rawRod p).upper axis) ∧
        (M : ℤ) ∣ (E p).upper (helper p) - (E p).lower (helper p)) ∧
      (∀ p ∈ J, ∀ j,
        (rawRod p).lower j - (E p).lower j < (growth : ℤ) ∧ (E p).upper j - (rawRod p).upper j < (growth : ℤ)) ∧
      (∀ p ∈ J, ∀ j ≠ axis,
        (E p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) gridMesh ∧
        (E p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) gridMesh ∧
        (A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) ∧
      (∀ p ∈ J, ∀ j ≠ own p, (E p).upper j - (E p).lower j ≤ ((rawBound + growth + growth : ℕ) : ℤ)) ∧
      ((J : Set ρ).Pairwise fun p q => (E p).SeparatedBy (E q) 1) ∧
      (∀ p ∈ J, (E p).SeparatedBy source.footprint 1 ∧ (E p).SeparatedBy (source.footprint.translate shift) 1) ∧
      raw ⊆ (J.biUnion fun p => (E p).finsetCells) ∧
      FiniteRegionTiling P (extrudedRegion movie time height ((J.biUnion fun p => (E p).finsetCells) \ raw)) ∧
      (∀ {ι : Type} (I : Finset ι) (W : ι → HalfOpenLatticeBox 3) (physical : Finset (Site 3)),
      let middle := I.biUnion fun p => (W p).finsetCells
      let wrapper := phaseCapCells A axis window.start window.finish ∪ middle
      let ambient := tailPrismBox time height plane
      let native := fun p => tailPrismBox time height (phaseLateralBox (W p) axis f)
      let z := fun k : ℕ => window.start + ((k * (M : ℕ) : ℕ) : ℤ)
      let activeW := fun k => I.filter fun p => (W p).lower axis ≤ z k ∧ z k + (M : ℤ) ≤ (W p).upper axis
      let padded := J.biUnion fun p => (E p).finsetCells
      (∀ p ∈ I, (W p).IsNestedIn (A.axisSlab axis window.start window.finish) ∧
        (W p).lower axis ≡ window.start [ZMOD (M : ℤ)] ∧ (W p).upper axis ≡ window.start [ZMOD (M : ℤ)]) →
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) middle = 0 →
      physical ⊆ wrapper → physical ⊆ A.finsetCells →
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
      (∀ p ∈ I, ∀ j ≠ axis,
        (W p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) gridMesh ∧
        (W p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) gridMesh) →
      (∀ b p, p ∈ I → (sourceFoot b).SeparatedBy (W p) 1) →
      (∀ k < window.n, RegionPathConnected LatticeUnitAdjacent
        (ambient.cells \ (((activeW k).biUnion fun p => (native p).finsetCells) : Set (Site 3)))) →
      (∀ k < window.n, (ambient.finsetCells \ (activeW k).biUnion (fun p => (native p).finsetCells)).Nonempty) →
      (∀ p ∈ J, ∀ q ∈ I, (E p).SeparatedBy (W q) 1) →
      Disjoint physical padded →
      FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) ((wrapper \ physical) \ padded) →
      FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \ (L.movieCells ∪ R.movieCells))) := by
  classical
  obtain ⟨D, hD, select⟩ := hP.exists_actualSingleMovePhase_four movie
  obtain ⟨C, hC, rounded⟩ := hP.exists_uniform_sourcePhasedFixedMeshContinuingFamily_four
  refine ⟨max D C, hD.trans_le (le_max_left _ _), ?_⟩
  intro M hM hDM
  obtain ⟨minimum, hMinimum, select⟩ := select M hM ((le_max_left _ _).trans hDM)
  refine ⟨minimum, C, hMinimum, hC, (le_max_right _ _).trans hDM, ?_⟩
  intro bound rawBound
  obtain ⟨gap, depth, mesh, hMesh, solve⟩ := select bound
  obtain ⟨gridMesh, hGridMesh, hGridPeriod, hGridBound⟩ := exists_commonPeriodicSingleMoveGrid M bound M.pos mesh depth
  refine ⟨gap, depth, mesh, gridMesh, hMesh, hGridMesh, hGridPeriod, hGridBound, ?_⟩
  intro r pad A window time height source shift before after residue axis sourceFoot L R clip e f plane
    hCHeight hHeight hPeriod hOrder hPhase hShift hKeep hEndsPeriod hTime hBefore hAfter hWidth hMargin hMoved
    hSourceNest hWall hSpan
  have hAxis : source.normal = axis := congrArg Prod.fst hPhase
  have hBounds (b : Bool) (j : Fin 3) (hj : j ≠ axis) :
      (sourceFoot b).upper j - (sourceFoot b).lower j ≤ (bound : ℤ) := by
    have hw := (hWidth j (by simpa only [hAxis] using hj)).2
    cases b
    · exact hw
    · change shift j + source.footprint.upper j - (shift j + source.footprint.lower j) ≤ (bound : ℤ)
      omega
  have hMargins (b : Bool) (j : Fin 3) (hj : j ≠ axis) :
      A.lower j + (depth axis : ℤ) ≤ (sourceFoot b).lower j ∧
        (sourceFoot b).upper j + (depth axis : ℤ) ≤ A.upper j := by
    have hj' : j ≠ source.normal := by simpa only [hAxis] using hj
    cases b
    · exact hMargin j hj'
    · exact hMoved j hj'
  obtain ⟨planePhase, basePhase, hBase, hBasePhase, hAvoid, hRead, round⟩ := rounded M hM gridMesh hGridMesh hGridPeriod
    A source.footprint (source.footprint.translate shift) movie axis residue time height window.start window.finish
    (r.2.val : ℤ) rawBound bound (depth axis) (hGridBound axis).2 hSpan hBounds hMargins
  refine ⟨planePhase, basePhase, hBase, hBasePhase, hAvoid, ?_⟩
  intro growth ρ J rawRod own helper raw hRawNest hRawWidth hOwn hRawBound hHelper hRawNS hRawWall
    hMeet hLower hUpper hApart hTargets
  obtain ⟨E, hE, hEGrid, _, hGrow, hShort, hPairs, hProtect, _, hRawSub, hShell⟩ := round
    J rawRod own helper (∅ : Finset Unit) (fun _ => A) hCHeight hPeriod window.startInside window.finishInside window.ordered
    window.startPhase window.finishPhase hRawNest hRawWidth hOwn hRawBound hHelper hRawNS hRawWall hMeet hLower hUpper
    hApart hTargets (fun _ _ _ h => (Finset.notMem_empty _ h).elim)
  refine ⟨E, (fun p hp => ⟨(hE p hp).1, (hE p hp).2.1,
    ((hE p hp).2.2.1).trans window.startPhase.symm, ((hE p hp).2.2.2.1).trans window.startPhase.symm,
    (hE p hp).2.2.2.2.1, (hE p hp).2.2.2.2.2.1, (hE p hp).2.2.2.2.2.2⟩),
    hGrow, hEGrid, hShort, hPairs, hProtect, hRawSub, hShell, ?_⟩
  intro ι I W physical middle wrapper ambient native z activeW padded
    hW hWQ hPhy hPhyA hCharge hWGrid hSourceW hNativePath hNativeNE hClear hPhySep hWrap
  have hEData (p : ρ) (hp : p ∈ J) : (E p).IsNestedIn A ∧
      max window.start ((E p).lower axis) ≡ window.start [ZMOD (M : ℤ)] ∧
      min window.finish ((E p).upper axis) ≡ window.start [ZMOD (M : ℤ)] ∧
      ∃ j ≠ axis, (M : ℤ) ∣ (E p).upper j - (E p).lower j :=
    ⟨(hE p hp).2.1, ((hE p hp).2.2.1).trans window.startPhase.symm,
      ((hE p hp).2.2.2.1).trans window.startPhase.symm,
      helper p, (hHelper p hp).2.1, (hE p hp).2.2.2.2.2.2⟩
  have hSourceE (b : Bool) (p : ρ) (hp : p ∈ J) : (sourceFoot b).SeparatedBy (E p) 1 := by
    cases b
    · obtain ⟨j, hj⟩ := (hProtect p hp).1
      exact ⟨j, hj.symm⟩
    · obtain ⟨j, hj⟩ := (hProtect p hp).2
      exact ⟨j, hj.symm⟩
  have hWProjected := originalGrid_projectedEndpoints A axis f gridMesh basePhase planePhase hBase I W hWGrid
  have hEProjected := originalGrid_projectedEndpoints A axis f gridMesh basePhase planePhase hBase J E
    (fun p hp j hj => ⟨(hEGrid p hp j hj).1, (hEGrid p hp j hj).2.1⟩)
  have hAvoidProjected := originalGrid_projectedWindowAvoidance A source.footprint (source.footprint.translate shift)
    axis f gridMesh (depth axis) basePhase planePhase hBase hAvoid
  have hForeign := constructedContinuingPlane_geometry C height hC hCHeight time A axis f J rawRod E hRawWidth
    (fun p hp => (hE p hp).1) (fun p hp => (hE p hp).2.1) (fun p hp j hj => (hEGrid p hp j hj).2.2)
  have hClipNest (b : Bool) : (clip b).footprint.IsNestedIn A := by
    cases b
    · exact hSourceNest false
    · exact hSourceNest true
  exact solve A window time height source shift before after gridMesh planePhase I W J E physical raw
    hPeriod hOrder hPhase hShift hKeep hEndsPeriod hClipNest hWall hW hWQ hPhy hPhyA hCharge hPhySep hEData
    hWrap hRawSub hShell (hGridBound axis).1 hHeight hTime hBefore hAfter hWidth hMargin hMoved
    (fun j => hSpan (axis.succAbove (f j)) (Fin.succAbove_ne _ _)) hWProjected hEProjected hAvoidProjected
    hSourceW hSourceE hNativePath hNativeNE hForeign hPairs hClear

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_constructedPositiveSingleMove_withReservedContinuingCutoff_four_p2mProof_0d1f767a90f0 := @ContinuousRectangleTilings.TwoAxisCondition.exists_constructedPositiveSingleMove_withReservedContinuingCutoff_four_p2mProof_0d1f767a90f0
