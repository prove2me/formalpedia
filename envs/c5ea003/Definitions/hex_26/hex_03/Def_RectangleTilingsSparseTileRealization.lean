-- Prove2me | Definitions.hex_26.hex_03.Def_RectangleTilingsSparseTileRealization
-- name    : RectangleTilingsSparseTileRealization
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:42:51.406371+00:00
-- url     : https://prove2.me/theorems/26036a4a-214c-502e-bb82-c8be98a133f8
-- title:
--   RectangleTilingsSparseTileRealization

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Definitions.hex_64.hex_da.Def_RectangleTilingsSparseLineRealization
import Definitions.hex_ad.hex_79.Def_RectangleTilingsUniformDenseTransfer
import Definitions.hex_2b.hex_5a.Def_RectangleTilingsTileReplacementStages
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c4.hex_24.Def_RectangleTilingsSparseRelationRealization
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_77.hex_45.Def_RectangleTilingsSparseContextTransport
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedRelationLayout
import Definitions.hex_7f.hex_27.Def_RectangleTilingsPreparedNeutralReplacement
import Definitions.hex_a9.hex_3a.Def_RectangleTilingsParticleTransportStages
import Definitions.hex_a2.hex_b0.Def_RectangleTilingsParticleStages
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_e4.hex_14.Def_RectangleTilingsDenseDispersalStages
import Definitions.hex_6e.hex_3a.Def_RectangleTilingsDenseDispersalPlan
import Definitions.hex_79.hex_b2.Def_RectangleTilingsDenseContextMovies
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_02.hex_e7.Def_RectangleTilingsParticleTransportPlan
import Definitions.hex_6b.hex_a8.Def_RectangleTilingsParticleParking
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace

/-! Actual tile-packet updates of arbitrary sparse boundary states. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.SparseRelationRealization
open TypedParticle ParticleBoundaryStages SparseDetours SparseDetourStages DenseDispersalPlan
open ProtectedRelationLayout RealizedParticleReplacement SparseContextTransport
open scoped Classical

/-- The geometric collar scale may be chosen after the period. It does
not need to be bounded by that period. -/
theorem primitive_geometry_at_cutoff {C D a M S g N B₀ : ℕ}
    {sizes : Box 2} {I : Finset (Offset sizes)} {axis : Fin 2} {p : Site 2}
    {E : PeelingOrder I axis} {K : ParkedTargets E p a M S}
    {fixed : Boundary a} {base : HalfOpenLatticeBox 2}
    (G : DenseContextMovies.Geometry C E K fixed base g N B₀)
    (hM : 0 < M) (hDa : D ≤ a) (hDg : 6 * D ≤ g) :
    StageGeometry D base fixed.anchors (square a) (macroGridBox p a sizes) := by
  have hbase (j : Fin 2) : (D : ℤ) ≤ base.upper j - base.lower j := by
    have hr := reach_nonneg N M B₀ a g hM
    have hd : (D : ℤ) ≤ a := by exact_mod_cast hDa
    have hroom := G.moving.room j
    have hg0 : (0 : ℤ) ≤ g := Int.natCast_nonneg _
    omega
  have hstatic := DenseContextMovies.stationary_of_margins fixed base hDa
    (by omega) (hDg.trans G.moving.gap_le) hbase G.fixedMargin G.fixedSeparated
  have hDg' : (D : ℤ) ≤ g := by exact_mod_cast (show D ≤ g by omega)
  have hDS : 6 * (D : ℤ) ≤ S := by exact_mod_cast hDg.trans G.moving.gap_le
  have hb : (macroGridBox p a sizes).IsNestedIn base := by
    apply G.moving.carrierMargin.nested
    intro j
    change p j ≤ p j + ((a * (sizes j : ℕ) : ℕ) : ℤ)
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  refine ⟨hbase, ?_, hstatic.thick, ?_, ?_, ?_⟩
  · intro tag ht
    cases tag
    · exact hb
    · exact hstatic.nested _ (by simpa [holeTags] using ht)
  · intro tag ht j
    cases tag
    · right
      have hm := (G.moving.carrierMargin j).1
      change (D : ℤ) ≤ (macroGridBox p a sizes).lower j - base.lower j
      omega
    · exact hstatic.lowerGap _ (by simpa [holeTags] using ht) j
  · intro tag ht j
    cases tag
    · right
      have hm := (G.moving.carrierMargin j).2
      change (D : ℤ) ≤ base.upper j - (macroGridBox p a sizes).upper j
      omega
    · exact hstatic.upperGap _ (by simpa [holeTags] using ht) j
  · intro u hu v hv hne
    cases u with
    | none =>
      cases v with
      | none => exact (hne rfl).elim
      | some v => exact (G.fixed_carrier_clear v (by simpa [holeTags] using hv)).lower_gap hDS
    | some u =>
      cases v with
      | none => exact ParticleTransportPlan.separated_symm ((G.fixed_carrier_clear u (by simpa [holeTags] using hu)).lower_gap hDS)
      | some v => exact hstatic.separated u (by simpa [holeTags] using hu) v (by simpa [holeTags] using hv) (fun he => hne (congrArg some he))

/-- A palette-only motion cutoff is selected before the period. The
remaining collar cutoff is selected afterwards and is required only of
the square side and boundary gaps. Both orientations preserve the exact
number of particles. -/
theorem exists_tile_update_uniform_motion_threshold {palette : Finset (Box 3)}
    (hpalette : TwoAxisCondition palette) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ palette, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∃ C : ℕ, 0 < C ∧ C₀ ≤ C ∧ ∀ (a g Q : ℕ) (_ha : 0 < a) (base : HalfOpenLatticeBox 2)
      (source : Boundary a) (c : Inventory M) (R : ↥palette) (old : Site 2) (z : ℤ) (reverse : Bool),
      C₀ ≤ (M : ℕ) → C ≤ a → Nat.ModEq (M : ℕ) a 1 → 6 * C ≤ g → source.anchors.card ≤ Q →
      IsSparse M base (relationGap Q a (M : ℕ) g) g source →
      source.inventory M = c + tilePacket M R.val old (if reverse then z + (R.val 0 : ℤ) else z) →
      (∀ j, (relationWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j) →
      ∃ target : Boundary a,
        target.inventory M = c + tilePacket M R.val old (if reverse then z else z + (R.val 0 : ℤ)) ∧
        IsSparse M base (relationGap Q a (M : ℕ) g) g target ∧
        target.anchors.card = source.anchors.card ∧ ∀ start : ℤ,
        ∃ (H : ℕ) (U : Boundary a), PositiveBoundaryStage palette base.finsetCells source U ∅ start H ∧
          PhaseMatched (M : ℕ) U target ∧
          U.inventory M = c + tilePacket M R.val old (if reverse then z else z + (R.val 0 : ℤ)) ∧
          ContextReplacement (Replacement palette M) (source.inventory M) (U.inventory M) ∧
          (M : ℕ) ∣ H ∧ 0 < H ∧ H ≤ 88 * (M : ℕ) ^ 3 + 4 * (M : ℕ) := by
  obtain ⟨Ct, _, htransfer⟩ := exists_dense_context_transfer_all_shapes_uniform_threshold hpalette
  obtain ⟨Cm, _, htransport⟩ := exists_boundary_transport_uniform_threshold hpalette
  obtain ⟨Cp, hprepend⟩ := exists_prepend_realizes_uniform_threshold hpalette
  let C₀ := Ct + Cm + Cp + 1
  have hCt : Ct ≤ C₀ := by dsimp [C₀]; omega
  have hCm : Cm ≤ C₀ := by dsimp [C₀]; omega
  have hCp : Cp ≤ C₀ := by dsimp [C₀]; omega
  refine ⟨C₀, by dsimp [C₀]; omega, ?_⟩
  intro M hM
  obtain ⟨Cz, _, htile⟩ := exists_realized_tile_threshold hpalette M hM
  let C := C₀ + Cz + 1
  have hC₀ : C₀ ≤ C := by dsimp [C]; omega
  have hCz : Cz ≤ C := by dsimp [C]; omega
  refine ⟨C, by dsimp [C]; omega, hC₀, ?_⟩
  intro a g Q ha base source c R old z reverse hCM hCa hphase hg hCount hSparse hInv hBase
  let zIn : ℤ := if reverse then z + (R.val 0 : ℤ) else z
  let zOut : ℤ := if reverse then z else z + (R.val 0 : ℤ)
  let sizes : Box 2 := tailBox R.val
  let I : Finset (Offset sizes) := Finset.univ
  obtain ⟨E⟩ := exists_peelingOrder I (0 : Fin 2)
  let gap := relationGap Q a (M : ℕ) g
  let height : Offset sizes → ℕ := fun _ => canonicalHeight M zIn
  let heightOut : Offset sizes → ℕ := fun _ => canonicalHeight M zOut
  obtain ⟨Aset, hAset, hFixInv, hActInv, hFixCard, hActCard, hc, hmerge⟩ :=
    exists_boundary_inventory_split M source c (tilePacket M R.val old zIn) hInv
  let active := restrictBoundary source Aset hAset
  let fixed := restrictBoundary source (source.anchors \ Aset) Finset.sdiff_subset
  have hActive : IsSparse M base gap g active := hSparse.restrict Aset hAset
  have hFixed : IsSparse M base gap g fixed := hSparse.restrict (source.anchors \ Aset) Finset.sdiff_subset
  have hFQ : fixed.anchors.card ≤ Q := (Finset.card_le_card Finset.sdiff_subset).trans hCount
  have hAcard : active.anchors.card = I.card := by
    simpa only [I, Finset.card_univ, tilePacket_card] using hActCard
  have hAP : active.anchors.card ≤ (M : ℕ) ^ 2 := by
    rw [hAcard]
    exact occupied_card_le_period_square (M : ℕ) sizes I (tailBox_side_le_period M R hM)
  have hsize : ∀ j, (sizes j : ℕ) ≤ (M : ℕ) := tailBox_side_le_period M R hM
  have hIP : I.card ≤ (M : ℕ) ^ 2 := occupied_card_le_period_square (M : ℕ) sizes I hsize
  have hW := workspace_uniform_bound a gap (M : ℕ) M.pos sizes (0 : Fin 2) hsize
  let T₀ := a * (M : ℕ) + max a gap + a + (M : ℕ)
  have haT : a ≤ T₀ := by dsimp [T₀]; have := hW.1; omega
  have hGap := relationGap_spec Q a (M : ℕ) g
  have hWidths := relationWidth_spec Q a (M : ℕ) g
  have hLayoutBase (j : Fin 2) : (layoutWidth Q ((M : ℕ) ^ 2) T₀ (M : ℕ) gap g (a * (M : ℕ)) a : ℤ) ≤
      base.upper j - base.lower j := by
    have hcut : (layoutWidth Q ((M : ℕ) ^ 2) T₀ (M : ℕ) gap g (a * (M : ℕ)) a : ℤ) ≤
        relationWidth Q a (M : ℕ) g := by exact_mod_cast hWidths.1
    exact hcut.trans (hBase j)
  obtain ⟨p, K, hres, G⟩ := exists_protected_relation_layout E base C₀ a (M : ℕ) g gap Q ((M : ℕ) ^ 2)
    T₀ (a * (M : ℕ)) fixed M.pos ha old hCM (hC₀.trans hCa) ((Nat.mul_le_mul_left 6 hC₀).trans hg) hGap.1 hGap.2.1 hFQ hIP haT hW.1 hW.2.2 hW.2.1
    hFixed.margin hFixed.separated hLayoutBase
  have hFixH : ∀ u ∈ fixed.anchors, fixed.height u ≤ 4 * (M : ℕ) := by
    intro u hu
    have := hFixed.height u hu
    omega
  have hh : ∀ o ∈ I, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ) :=
    fun _ _ => canonicalHeight_range M zIn
  obtain ⟨T, hTd, hTs, hTdur⟩ := htransfer M hM E K ha fixed height base g (Q + (M : ℕ) ^ 2 + 1)
    (a * (M : ℕ)) (G.mono hCt) (4 * (M : ℕ)) (dvd_mul_left _ _) le_rfl hh hFixH (offset_univ_card_pos sizes)
  have hhOut : ∀ o ∈ I, (M : ℕ) ≤ heightOut o ∧ heightOut o < 2 * (M : ℕ) :=
    fun _ _ => canonicalHeight_range M zOut
  obtain ⟨T', hTd', hTsOut, hTdurOut⟩ := htransfer M hM E K ha fixed heightOut base g (Q + (M : ℕ) ^ 2 + 1)
    (a * (M : ℕ)) (G.mono hCt) (4 * (M : ℕ)) (dvd_mul_left _ _) le_rfl hhOut hFixH (offset_univ_card_pos sizes)
  let parkedOut := parkedBoundary E K ha heightOut I.card
  have hFBOut : Disjoint fixed.footprints parkedOut.footprints := G.fixed_disjoint_parkedBoundary ha heightOut I.card
  have hTsOut' : T'.sparse = fixed.append parkedOut hFBOut := hTsOut
  have hParkOutInv : parkedOut.inventory M = tilePacket M R.val old zOut := by
    exact ((parked_inventory_eq_macro G ha (canonicalHeight M zOut)).trans
      (canonical_macro_tile_inventory M R.val p a ha hphase zOut)).trans (tilePacket_modEq M R.val p old zOut hres)
  have hTargetInv : T'.sparse.inventory M = c + tilePacket M R.val old zOut := by
    rw [hTsOut', Boundary.append_inventory fixed parkedOut ha M hFBOut, hParkOutInv, hFixInv]
  have hCrossOut : ∀ u ∈ parkedOut.anchors, ∀ v ∈ fixed.anchors,
      (square a u).SeparatedBy (square a v) (gap : ℤ) := by
    intro u hu v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact G.parkingSeparated i v hv
  have hTargetSparse : IsSparse M base gap g T'.sparse := by
    rw [hTsOut']
    exact hFixed.append (parked_sparse G ha heightOut hhOut) hFBOut hCrossOut
  have hTargetCard : T'.sparse.anchors.card = source.anchors.card := by
    rw [← inventory_card M T'.sparse, hTargetInv, Multiset.card_add,
      ← inventory_card M source, hInv, Multiset.card_add, tilePacket_card, tilePacket_card]
  let parked := parkedBoundary E K ha height I.card
  have hFB : Disjoint fixed.footprints parked.footprints := G.fixed_disjoint_parkedBoundary ha height I.card
  have hTs' : T.sparse = fixed.append parked hFB := hTs
  have hParkInv : parked.inventory M = tilePacket M R.val old zIn :=
    ((parked_inventory_eq_macro G ha (canonicalHeight M zIn)).trans
      (canonical_macro_tile_inventory M R.val p a ha hphase zIn)).trans (tilePacket_modEq M R.val p old zIn hres)
  have hABinv : active.inventory M = parked.inventory M := hActInv.trans hParkInv.symm
  have hParkHeight : ∀ u ∈ parked.anchors, (M : ℕ) ≤ parked.height u ∧ parked.height u < 2 * (M : ℕ) := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    dsimp only [parked, parkedBoundary]
    rw [Boundary.ofIndexed_height]
    exact canonicalHeight_range M zIn
  have hParkSep : ∀ u ∈ parked.anchors, ∀ v ∈ parked.anchors, u ≠ v →
      (square a u).SeparatedBy (square a v) (gap : ℤ) := by
    intro u hu v hv hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    exact K.separated i j (fun he => hne (congrArg (parkingEmbedding E K ha) he))
  have hParkClear : ∀ u ∈ parked.anchors, ∀ v ∈ fixed.anchors,
      (square a u).SeparatedBy (square a v) (gap : ℤ) := by
    intro u hu v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact G.parkingSeparated i v hv
  have hParkMargin : ∀ u ∈ parked.anchors, BoundaryMargin a g base u := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact G.moving.parkedMargin i
  have hActiveClear : ∀ u ∈ active.anchors, ∀ v ∈ fixed.anchors,
      (square a u).SeparatedBy (square a v) (gap : ℤ) := by
    intro u hu v hv
    have hv' := Finset.mem_sdiff.mp hv
    have hne : u ≠ v := fun he => hv'.2 (he ▸ hu)
    exact hSparse.separated u (hAset hu) v hv'.1 hne
  have hTransportBase (j : Fin 2) : (transportWidth Q ((M : ℕ) ^ 2) a (M : ℕ) gap g : ℤ) ≤
      base.upper j - base.lower j := by
    have hcut : (transportWidth Q ((M : ℕ) ^ 2) a (M : ℕ) gap g : ℤ) ≤ relationWidth Q a (M : ℕ) g := by
      exact_mod_cast hWidths.2
    exact hcut.trans (hBase j)
  have hcMacro : Disjoint fixed.footprints (Boundary.ofMacroGrid p a ha sizes (canonicalHeight M zIn)).footprints := by
    rw [Boundary.macro_footprints]
    exact G.fixed_disjoint_carrier
  have hTmatch : PhaseMatched (M : ℕ) T.dense (fixed.append (Boundary.ofMacroGrid p a ha sizes (canonicalHeight M zIn)) hcMacro) := by
    rw [hTd]
    exact full_dense_phase_macro (G.mono hCt) ha (canonicalHeight M zIn) hcMacro
  have hcMacroOut : Disjoint fixed.footprints (Boundary.ofMacroGrid p a ha sizes (canonicalHeight M zOut)).footprints := by
    rw [Boundary.macro_footprints]
    exact G.fixed_disjoint_carrier
  have hTmatchOut : PhaseMatched (M : ℕ) T'.dense (fixed.append (Boundary.ofMacroGrid p a ha sizes (canonicalHeight M zOut)) hcMacroOut) := by
    rw [hTd']
    exact full_dense_phase_macro (G.mono hCt) ha (canonicalHeight M zOut) hcMacroOut
  have hGeom : StageGeometry Cz base fixed.anchors (square a) (updatePacketFootprint R.val a p) :=
    primitive_geometry_at_cutoff G M.pos (hCz.trans hCa) ((Nat.mul_le_mul_left 6 hCz).trans hg)
  have hFits : fixed.Fits base.finsetCells (4 * (M : ℕ)) :=
    fun u hu => ⟨hFixH u hu, DenseContextMovies.square_subset_of_margin (hFixed.margin u hu)⟩
  refine ⟨T'.sparse, hTargetInv, hTargetSparse, hTargetCard, ?_⟩
  intro start
  obtain ⟨U₀, hMove, hpMove, hMoveInv, _⟩ := htransport M hM a gap g Q ((M : ℕ) ^ 2) ha base fixed active parked hc hFB
    (hCm.trans hCM) ((hCm.trans hC₀).trans hCa) ((Nat.mul_le_mul_left 6 (hCm.trans hC₀)).trans hg) hGap.1 hGap.2.2 hFQ hAP
    hActive.separated hParkSep hActiveClear hParkClear hActive.margin hParkMargin hFixed.separated hFixed.margin
    (fun u hu => by have := hFixed.height u hu; omega) hActive.height hParkHeight hABinv
    (by rw [hAcard]; exact offset_univ_card_pos sizes) hTransportBase start
  let L := (2 * active.anchors.card) * (20 * (M : ℕ))
  have hMove' : PositiveBoundaryStage palette base.finsetCells source U₀ ∅ start L :=
    ParticleTransportStages.PositiveBoundaryStage.of_agrees hMove hmerge ⟨rfl, fun _ _ => rfl⟩
  have hpMove' : PhaseMatched (M : ℕ) U₀ T.sparse := by simpa only [hTs'] using hpMove
  have hMoveInv' : U₀.inventory M = source.inventory M := hMoveInv.trans (agrees_inventory_eq M hmerge)
  have hRule : Realizes palette M base.finsetCells fixed
      (tilePacket M R.val p zIn) (tilePacket M R.val p zOut) T.sparse T'.sparse
      (start + (L : ℤ)) (T.duration + 4 * (M : ℕ) + T'.duration) := by
    cases reverse with
    | false =>
      exact (htile base a ha fixed R p z T T' hcMacro hcMacroOut hGeom (hCz.trans hCa) hphase hFits
        hTmatch hTmatchOut (start + (L : ℤ))).1
    | true =>
      exact (htile base a ha fixed R p z T' T hcMacroOut hcMacro hGeom (hCz.trans hCa) hphase hFits
        hTmatchOut hTmatch (start + (L : ℤ))).2
  rw [tilePacket_modEq M R.val p old zIn hres, tilePacket_modEq M R.val p old zOut hres] at hRule
  have hML : (M : ℕ) ∣ L := dvd_mul_of_dvd_right (dvd_mul_left (M : ℕ) 20) (2 * active.anchors.card)
  have hMD : (M : ℕ) ∣ T.duration + 4 * (M : ℕ) + T'.duration :=
    dvd_add (dvd_add T.period (dvd_mul_left _ _)) T'.period
  obtain ⟨hReal, hPeriod⟩ := hprepend M hM fixed source U₀ T.sparse T'.sparse _ _ start
    ((hCp.trans hC₀).trans hCa) hML hMD hMove' hpMove' hMoveInv' hRule
  obtain ⟨R, hRi, hRp, hRc⟩ := hReal
  have hPos : PositiveBoundaryStage palette base.finsetCells source R.output ∅ start (L + (T.duration + 4 * (M : ℕ) + T'.duration)) := by
    simpa only [hRi] using R.positive
  have hContext : ContextReplacement (Replacement palette M) (source.inventory M) (R.output.inventory M) := by
    simpa only [hRi] using hRc
  have hTdBound : T.duration ≤ 24 * (M : ℕ) ^ 3 := by
    rw [hTdur]
    exact movie_duration_le_period_cube (M : ℕ) I.card hIP
  have hLBound : L ≤ 40 * (M : ℕ) ^ 3 := transport_duration_le_period_cube (M : ℕ) active.anchors.card hAP
  have hTdOutBound : T'.duration ≤ 24 * (M : ℕ) ^ 3 := by
    rw [hTdurOut]
    exact movie_duration_le_period_cube (M : ℕ) I.card hIP
  have hDBound : T.duration + 4 * (M : ℕ) + T'.duration ≤ 48 * (M : ℕ) ^ 3 + 4 * (M : ℕ) :=
    replacement_duration_le_period_cube (M : ℕ) _ _ hTdBound hTdOutBound
  exact ⟨_, R.output, hPos, hRp, (phase_inventory_eq M hRp).trans hTargetInv, hContext, hPeriod,
    by have := M.pos; omega, transported_replacement_duration_bound (M : ℕ) L _ hLBound hDBound⟩


end ContinuousRectangleTilings.SparseRelationRealization


