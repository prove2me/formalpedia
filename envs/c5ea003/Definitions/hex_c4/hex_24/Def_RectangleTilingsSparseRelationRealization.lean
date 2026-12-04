-- Prove2me | Definitions.hex_c4.hex_24.Def_RectangleTilingsSparseRelationRealization
-- name    : RectangleTilingsSparseRelationRealization
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:41:21.968884+00:00
-- url     : https://prove2.me/theorems/c42424db-7557-578f-9dd2-4123e5d66541
-- title:
--   RectangleTilingsSparseRelationRealization

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Definitions.hex_75.hex_cf.Def_RectangleTilingsUniformNeutralParticleStages
import Definitions.hex_77.hex_45.Def_RectangleTilingsSparseContextTransport
import Definitions.hex_74.hex_1f.Def_RectangleTilingsSparseParticleBoundaryMotion
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedRelationLayout
import Definitions.hex_7f.hex_27.Def_RectangleTilingsPreparedNeutralReplacement
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_6e.hex_3a.Def_RectangleTilingsDenseDispersalPlan
import Definitions.hex_79.hex_b2.Def_RectangleTilingsDenseContextMovies
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_a9.hex_3a.Def_RectangleTilingsParticleTransportStages
import Definitions.hex_e4.hex_14.Def_RectangleTilingsDenseDispersalStages
import Definitions.hex_69.hex_3b.Def_RectangleTilingsNeutralParticleStages
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_35.hex_98.Def_RectangleTilingsDenseMacroBoundaries
import Definitions.hex_02.hex_e7.Def_RectangleTilingsParticleTransportPlan

/-! # Actual sparse-state realizations of inventory relations -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.SparseRelationRealization

open TypedParticle ParticleBoundaryStages SparseDetours SparseDetourStages DenseDispersalPlan
open ProtectedRelationLayout RealizedParticleReplacement SparseContextTransport
open scoped Classical

structure IsSparse {a : ℕ} (M : ℕ+) (base : HalfOpenLatticeBox 2) (gap g : ℕ) (B : Boundary a) : Prop where
  height : ∀ u ∈ B.anchors, (M : ℕ) ≤ B.height u ∧ B.height u < 2 * (M : ℕ)
  margin : ∀ u ∈ B.anchors, BoundaryMargin a g base u
  separated : ∀ u ∈ B.anchors, ∀ v ∈ B.anchors, u ≠ v → (square a u).SeparatedBy (square a v) (gap : ℤ)

theorem IsSparse.restrict {a : ℕ} {M : ℕ+} {base : HalfOpenLatticeBox 2} {gap g : ℕ} {B : Boundary a}
    (h : IsSparse M base gap g B) (I : Finset (Site 2)) (hI : I ⊆ B.anchors) :
    IsSparse M base gap g (restrictBoundary B I hI) :=
  ⟨fun u hu => h.height u (hI hu), fun u hu => h.margin u (hI hu),
    fun u hu v hv hne => h.separated u (hI hu) v (hI hv) hne⟩

theorem IsSparse.append {a : ℕ} {M : ℕ+} {base : HalfOpenLatticeBox 2} {gap g : ℕ} {F A : Boundary a}
    (hF : IsSparse M base gap g F) (hA : IsSparse M base gap g A)
    (hc : Disjoint F.footprints A.footprints)
    (hcross : ∀ u ∈ A.anchors, ∀ v ∈ F.anchors, (square a u).SeparatedBy (square a v) (gap : ℤ)) :
    IsSparse M base gap g (F.append A hc) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    by_cases hf : u ∈ F.anchors
    · change (M : ℕ) ≤ (if u ∈ F.anchors then F.height u else A.height u) ∧
        (if u ∈ F.anchors then F.height u else A.height u) < 2 * (M : ℕ)
      simpa only [if_pos hf] using hF.height u hf
    · have ha : u ∈ A.anchors := (Finset.mem_union.mp hu).resolve_left hf
      change (M : ℕ) ≤ (if u ∈ F.anchors then F.height u else A.height u) ∧
        (if u ∈ F.anchors then F.height u else A.height u) < 2 * (M : ℕ)
      simpa only [if_neg hf] using hA.height u ha
  · intro u hu
    exact (Finset.mem_union.mp hu).elim (hF.margin u) (hA.margin u)
  · intro u hu v hv hne
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
    · exact hF.separated u hu v hv hne
    · exact ParticleTransportPlan.separated_symm (hcross v hv u hu)
    · exact hcross u hu v hv
    · exact hA.separated u hu v hv hne

theorem parked_sparse {C a S g N B₀ : ℕ} {M : ℕ+} {sizes : Box 2} {I : Finset (Offset sizes)} {axis : Fin 2}
    {p : Site 2} {E : PeelingOrder I axis} {K : ParkedTargets E p a (M : ℕ) S}
    {fixed : Boundary a} {base : HalfOpenLatticeBox 2}
    (G : DenseContextMovies.Geometry C E K fixed base g N B₀) (ha : 0 < a) (height : Offset sizes → ℕ)
    (hh : ∀ o ∈ I, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) :
    IsSparse M base S g (parkedBoundary E K ha height I.card) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    unfold parkedBoundary
    rw [Boundary.ofIndexed_height]
    exact hh (E.offset i) (E.enumeration i).property
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact G.moving.parkedMargin i
  · intro u hu v hv hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    exact K.separated i j (fun he => hne (congrArg (parkingEmbedding E K ha) he))

theorem parked_inventory_eq_subset {C a S g N B₀ : ℕ} {M : ℕ+} {sizes : Box 2} {I : Finset (Offset sizes)} {axis : Fin 2}
    {p : Site 2} {E : PeelingOrder I axis} {K : ParkedTargets E p a (M : ℕ) S}
    {fixed : Boundary a} {base : HalfOpenLatticeBox 2}
    (G : DenseContextMovies.Geometry C E K fixed base g N B₀) (ha : 0 < a) (height : Offset sizes → ℕ) :
    (parkedBoundary E K ha height I.card).inventory M = (Boundary.macroSubset p a ha sizes I height).inventory M := by
  have hd := DenseContextMovies.wholePose_start_agrees G ha height
  have hs := DenseContextMovies.wholePose_finish_agrees G ha height
  have heq := (agrees_inventory_eq M hd).symm.trans
    ((DenseContextMovies.wholePose_inventory_preserved M G ha height 0 I.card).trans (agrees_inventory_eq M hs))
  change (fixed.append (Boundary.macroSubset p a ha sizes I height) (G.fixed_disjoint_macroSubset ha I height)).inventory M =
    (fixed.append (parkedBoundary E K ha height I.card) (G.fixed_disjoint_parkedBoundary ha height I.card)).inventory M at heq
  rw [Boundary.append_inventory fixed _ ha M, Boundary.append_inventory fixed _ ha M] at heq
  exact (add_left_cancel heq).symm

theorem parked_inventory_eq_macro {C a S g N B₀ : ℕ} {M : ℕ+} {sizes : Box 2} {axis : Fin 2}
    {p : Site 2} {E : PeelingOrder (Finset.univ : Finset (Offset sizes)) axis} {K : ParkedTargets E p a (M : ℕ) S}
    {fixed : Boundary a} {base : HalfOpenLatticeBox 2}
    (G : DenseContextMovies.Geometry C E K fixed base g N B₀) (ha : 0 < a) (height : ℕ) :
    (parkedBoundary E K ha (fun _ => height) (Finset.univ : Finset (Offset sizes)).card).inventory M =
      (Boundary.ofMacroGrid p a ha sizes height).inventory M :=
  (parked_inventory_eq_subset G ha _).trans (agrees_inventory_eq M (macroSubset_univ_agrees_macro p a ha sizes height))

theorem unit_macroGridBox (p : Site 2) (a : ℕ) : macroGridBox p a (fun _ => 1) = square a p := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> simp [macroGridBox, runGeometryBox, square]

theorem empty_parked_anchors {sizes : Box 2} {I : Finset (Offset sizes)} {axis : Fin 2}
    {p : Site 2} {a M S : ℕ} (E : PeelingOrder I axis) (K : ParkedTargets E p a M S)
    (ha : 0 < a) (height : Offset sizes → ℕ) : (parkedBoundary E K ha height 0).anchors = ∅ := by
  simp [parkedBoundary, Boundary.ofIndexed, parkedIndices]

theorem primitive_geometry {C a M S g N B₀ : ℕ} {sizes : Box 2} {I : Finset (Offset sizes)} {axis : Fin 2}
    {p : Site 2} {E : PeelingOrder I axis} {K : ParkedTargets E p a M S}
    {fixed : Boundary a} {base : HalfOpenLatticeBox 2}
    (G : DenseContextMovies.Geometry C E K fixed base g N B₀) (ha : 0 < a) (height : Offset sizes → ℕ) (hM : 0 < M) :
    StageGeometry C base fixed.anchors (square a) (macroGridBox p a sizes) := by
  have hG := G.foreign_geometry ha height hM 0
  have he : (DenseContextMovies.foreignPrefix G ha height 0).anchors = fixed.anchors := by
    change fixed.anchors ∪ (parkedBoundary E K ha height 0).anchors = fixed.anchors
    rw [empty_parked_anchors, Finset.union_empty]
  rwa [he] at hG

theorem parkedBoundary_inventory_phaseZero {C a M S g N B₀ : ℕ} {I : Finset (Offset (fun _ : Fin 2 => (1 : ℕ+)))}
    {axis : Fin 2} {p : Site 2} {E : PeelingOrder I axis} {K : ParkedTargets E p a M S}
    {fixed : Boundary a} {base : HalfOpenLatticeBox 2}
    (period : ℕ+) (hperiod : (period : ℕ) = M)
    (G : DenseContextMovies.Geometry C E K fixed base g N B₀) (ha : 0 < a)
    (hI : I = Finset.univ) :
    (parkedBoundary E K ha (fun _ => M) I.card).inventory period = inventoryAtom period (anchorAtHeight p 0) := by
  subst M
  subst I
  have hc : Disjoint fixed.footprints (Boundary.ofMacroGrid p a ha (fun _ => 1) (period : ℕ)).footprints := by
    rw [Boundary.macro_footprints, unit_macroGridBox]
    simpa only [unit_macroGridBox] using G.fixed_disjoint_carrier
  have hp := full_dense_phase_macro G ha (period : ℕ) hc
  have hcs : Disjoint fixed.footprints (Boundary.single a p (period : ℕ)).footprints := by
    rw [Boundary.single_footprints]
    simpa only [Boundary.macro_footprints, unit_macroGridBox] using hc
  have hu := DenseContextMovies.agrees_append_right fixed (macro_unit_agrees_single p a ha (period : ℕ)) hc
    hcs
  have hdenseInv := (phase_inventory_eq period (hp.trans (hu.phaseMatched _)))
  have hwholeInv := DenseContextMovies.wholePose_inventory_preserved period G ha (fun _ => (period : ℕ)) 0
    (Finset.univ : Finset (Offset (fun _ : Fin 2 => (1 : ℕ+)))).card
  have hd := DenseContextMovies.wholePose_start_agrees G ha (fun _ => (period : ℕ))
  have hs := DenseContextMovies.wholePose_finish_agrees G ha (fun _ => (period : ℕ))
  have heq : (DenseContextMovies.denseBoundary G ha (fun _ => (period : ℕ))).inventory period =
      (DenseContextMovies.sparseBoundary G ha (fun _ => (period : ℕ))).inventory period :=
    (agrees_inventory_eq period hd).symm.trans (hwholeInv.trans (agrees_inventory_eq period hs))
  rw [hdenseInv, Boundary.append_inventory fixed _ ha period] at heq
  change fixed.inventory period + (Boundary.single a p (period : ℕ)).inventory period =
    (fixed.append (parkedBoundary E K ha (fun _ => (period : ℕ))
      (Finset.univ : Finset (Offset (fun _ : Fin 2 => (1 : ℕ+)))).card)
      (G.fixed_disjoint_parkedBoundary ha (fun _ => (period : ℕ))
        (Finset.univ : Finset (Offset (fun _ : Fin 2 => (1 : ℕ+)))).card)).inventory period at heq
  rw [Boundary.append_inventory fixed _ ha period] at heq
  have hpacket := add_left_cancel heq
  rw [← hpacket, Boundary.single_inventory]
  unfold inventoryAtom
  exact congrArg (fun t : TypeAtPeriod period => ({t} : Inventory period)) (phaseZero_kind period p)

/-- Complete phase-zero deletion from an arbitrary supplied canonical
sparse state: actual selection, fresh arena, transport, gather, deletion,
and positive joins. The output context is a literal subset of the input. -/
theorem exists_phaseZero_deletion_uniform_threshold {palette : Finset (Box 3)} (hpalette : TwoAxisCondition palette)
    : ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ palette, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∀ (a g Q : ℕ) (_ha : 0 < a) (base : HalfOpenLatticeBox 2)
      (source : Boundary a) (c : Inventory M) (old : Site 2),
      C ≤ (M : ℕ) → C ≤ a → 6 * C ≤ g → source.anchors.card ≤ Q →
      IsSparse M base (relationGap Q a (M : ℕ) g) g source →
      source.inventory M = c + inventoryAtom M (anchorAtHeight old 0) →
      (∀ j, (relationWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j) →
      ∃ target : Boundary a, target.inventory M = c ∧
        IsSparse M base (relationGap Q a (M : ℕ) g) g target ∧
        target.anchors.card + 1 = source.anchors.card ∧ ∀ start : ℤ,
        ∃ (H : ℕ) (U : Boundary a), PositiveBoundaryStage palette base.finsetCells source U ∅ start H ∧
          PhaseMatched (M : ℕ) U target ∧ U.inventory M = c ∧
          ContextReplacement (Replacement palette M) (source.inventory M) (U.inventory M) ∧
          (M : ℕ) ∣ H ∧ 0 < H ∧ H ≤ 88 * (M : ℕ) ^ 3 + 4 * (M : ℕ) := by
  let sizes : Box 2 := fun _ => 1
  let I : Finset (Offset sizes) := Finset.univ
  obtain ⟨E⟩ := exists_peelingOrder I (0 : Fin 2)
  obtain ⟨Ct, _, htransfer⟩ := exists_dense_context_transfer_uniform_threshold
    (occupied := I) (axis := (0 : Fin 2)) hpalette
  obtain ⟨Cm, _, htransport⟩ := exists_boundary_transport_uniform_threshold hpalette
  obtain ⟨Cz, _, hzero⟩ := exists_realized_phaseZero_uniform_threshold hpalette
  obtain ⟨Cp, hprepend⟩ := exists_prepend_realizes_uniform_threshold hpalette
  let C := Ct + Cm + Cz + Cp + 1
  have hCt : Ct ≤ C := by dsimp [C]; omega
  have hCm : Cm ≤ C := by dsimp [C]; omega
  have hCz : Cz ≤ C := by dsimp [C]; omega
  have hCp : Cp ≤ C := by dsimp [C]; omega
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro M hM a g Q ha base source c old hCM hCa hg hCount hSparse hInv hBase
  let gap := relationGap Q a (M : ℕ) g
  let height : Offset sizes → ℕ := fun _ => (M : ℕ)
  obtain ⟨Aset, hAset, hFixInv, hActInv, hFixCard, hActCard, hc, hmerge⟩ :=
    exists_boundary_inventory_split M source c (inventoryAtom M (anchorAtHeight old 0)) hInv
  let active := restrictBoundary source Aset hAset
  let fixed := restrictBoundary source (source.anchors \ Aset) Finset.sdiff_subset
  have hActive : IsSparse M base gap g active := hSparse.restrict Aset hAset
  have hFixed : IsSparse M base gap g fixed := hSparse.restrict (source.anchors \ Aset) Finset.sdiff_subset
  have hFQ : fixed.anchors.card ≤ Q := (Finset.card_le_card Finset.sdiff_subset).trans hCount
  have hAone : active.anchors.card = 1 := by
    simpa only [inventoryAtom, Multiset.card_singleton] using hActCard
  have hAP : active.anchors.card ≤ (M : ℕ) ^ 2 := by rw [hAone]; have := M.pos; nlinarith
  have hsize : ∀ j, (sizes j : ℕ) ≤ (M : ℕ) := fun _ => M.pos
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
  obtain ⟨p, K, hres, G⟩ := exists_protected_relation_layout E base C a (M : ℕ) g gap Q ((M : ℕ) ^ 2)
    T₀ (a * (M : ℕ)) fixed M.pos ha old hCM hCa hg hGap.1 hGap.2.1 hFQ hIP haT hW.1 hW.2.2 hW.2.1
    hFixed.margin hFixed.separated hLayoutBase
  have hFixH : ∀ u ∈ fixed.anchors, fixed.height u ≤ 4 * (M : ℕ) := by
    intro u hu
    have := hFixed.height u hu
    omega
  have hh : ∀ o ∈ I, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ) :=
    fun _ _ => ⟨le_rfl, by have := M.pos; dsimp [height]; omega⟩
  obtain ⟨T, hTd, hTs, hTdur⟩ := htransfer M hM E K ha fixed height base g (Q + (M : ℕ) ^ 2 + 1)
    (a * (M : ℕ)) (G.mono hCt) (4 * (M : ℕ)) (dvd_mul_left _ _) le_rfl hh hFixH (offset_univ_card_pos sizes)
  let parked := parkedBoundary E K ha height I.card
  have hFB : Disjoint fixed.footprints parked.footprints := G.fixed_disjoint_parkedBoundary ha height I.card
  have hTs' : T.sparse = fixed.append parked hFB := hTs
  have hParkInv : parked.inventory M = inventoryAtom M (anchorAtHeight old 0) :=
    (parkedBoundary_inventory_phaseZero M rfl G ha rfl).trans (phaseZero_modEq M p old hres)
  have hABinv : active.inventory M = parked.inventory M := hActInv.trans hParkInv.symm
  have hParkHeight : ∀ u ∈ parked.anchors, (M : ℕ) ≤ parked.height u ∧ parked.height u < 2 * (M : ℕ) := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    dsimp only [parked, parkedBoundary]
    rw [Boundary.ofIndexed_height]
    exact ⟨le_rfl, by have := M.pos; dsimp [height]; omega⟩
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
  have hcSingle : Disjoint fixed.footprints (Boundary.single a p (M : ℕ)).footprints := by
    rw [Boundary.single_footprints]
    simpa only [sizes, unit_macroGridBox] using G.fixed_disjoint_carrier
  have hcMacro : Disjoint fixed.footprints (Boundary.ofMacroGrid p a ha sizes (M : ℕ)).footprints := by
    rw [Boundary.macro_footprints, unit_macroGridBox]
    simpa only [Boundary.single_footprints] using hcSingle
  have hTmatch : PhaseMatched (M : ℕ) T.dense (fixed.append (Boundary.single a p (M : ℕ)) hcSingle) := by
    have hm : PhaseMatched (M : ℕ) T.dense (fixed.append (Boundary.ofMacroGrid p a ha sizes (M : ℕ)) hcMacro) := by
      rw [hTd]
      exact full_dense_phase_macro (G.mono hCt) ha (M : ℕ) hcMacro
    exact hm.trans ((DenseContextMovies.agrees_append_right fixed (macro_unit_agrees_single p a ha (M : ℕ))
      hcMacro hcSingle).phaseMatched _)
  have hGeom : StageGeometry C base fixed.anchors (square a) (square a p) := by
    have hg' := primitive_geometry G ha height M.pos
    simpa only [sizes, unit_macroGridBox] using hg'
  have hFits : fixed.Fits base.finsetCells (4 * (M : ℕ)) :=
    fun u hu => ⟨hFixH u hu, DenseContextMovies.square_subset_of_margin (hFixed.margin u hu)⟩
  have hCardEq : fixed.anchors.card + 1 = source.anchors.card := by
    rw [← inventory_card M source, hInv, Multiset.card_add]
    simpa only [inventoryAtom, Multiset.card_singleton] using congrArg (fun n => n + 1) hFixCard
  refine ⟨fixed, hFixInv, hFixed, hCardEq, ?_⟩
  intro start
  obtain ⟨U₀, hMove, hpMove, hMoveInv, _⟩ := htransport M hM a gap g Q ((M : ℕ) ^ 2) ha base fixed active parked hc hFB
    (hCm.trans hCM) (hCm.trans hCa) ((Nat.mul_le_mul_left 6 hCm).trans hg) hGap.1 hGap.2.2 hFQ hAP
    hActive.separated hParkSep hActiveClear hParkClear hActive.margin hParkMargin hFixed.separated hFixed.margin
    (fun u hu => by have := hFixed.height u hu; omega) hActive.height hParkHeight hABinv
    (by rw [hAone]; omega) hTransportBase start
  let L := (2 * active.anchors.card) * (20 * (M : ℕ))
  have hMove' : PositiveBoundaryStage palette base.finsetCells source U₀ ∅ start L :=
    ParticleTransportStages.PositiveBoundaryStage.of_agrees hMove hmerge ⟨rfl, fun _ _ => rfl⟩
  have hpMove' : PhaseMatched (M : ℕ) U₀ T.sparse := by simpa only [hTs'] using hpMove
  have hMoveInv' : U₀.inventory M = source.inventory M := hMoveInv.trans (agrees_inventory_eq M hmerge)
  obtain ⟨_, hDeath⟩ := hzero M hM base a fixed p T hcSingle (hGeom.mono hCz) (hCz.trans hCa) (hCz.trans hCM)
    hFits hTmatch (start + (L : ℤ))
  rw [phaseZero_modEq M p old hres] at hDeath
  have hML : (M : ℕ) ∣ L := dvd_mul_of_dvd_right (dvd_mul_left (M : ℕ) 20) (2 * active.anchors.card)
  have hMD : (M : ℕ) ∣ T.duration + 4 * (M : ℕ) := dvd_add T.period (dvd_mul_left _ _)
  obtain ⟨hReal, hPeriod⟩ := hprepend M hM fixed source U₀ T.sparse fixed _ 0 start (hCp.trans hCa) hML hMD
    hMove' hpMove' hMoveInv' hDeath
  obtain ⟨R, hRi, hRp, hRc⟩ := hReal
  have hPos : PositiveBoundaryStage palette base.finsetCells source R.output ∅ start (L + (T.duration + 4 * (M : ℕ))) := by
    simpa only [hRi] using R.positive
  have hContext : ContextReplacement (Replacement palette M) (source.inventory M) (R.output.inventory M) := by
    simpa only [hRi] using hRc
  have hTdBound : T.duration ≤ 24 * (M : ℕ) ^ 3 := by
    rw [hTdur]
    exact movie_duration_le_period_cube (M : ℕ) I.card hIP
  have hLBound : L ≤ 40 * (M : ℕ) ^ 3 := transport_duration_le_period_cube (M : ℕ) active.anchors.card hAP
  have hDBound : T.duration + 4 * (M : ℕ) ≤ 48 * (M : ℕ) ^ 3 + 4 * (M : ℕ) := by omega
  exact ⟨_, R.output, hPos, hRp, (phase_inventory_eq M hRp).trans hFixInv, hContext, hPeriod,
    by have := M.pos; omega, transported_replacement_duration_bound (M : ℕ) L _ hLBound hDBound⟩



theorem phaseRow_card (M : ℕ+) (axis : Fin 2) (u : Site 3) : (phaseRow M axis u).card = (M : ℕ) := by
  simp [phaseRow, inventoryAtom]

theorem tilePacket_card (M : ℕ+) (R : Box 3) (p : Site 2) (z : ℤ) :
    (tilePacket M R p z).card = Fintype.card (Offset (tailBox R)) := by simp [tilePacket, inventoryAtom]







/-- Complete positive phase-zero birth. The old sparse state is kept as
the literal context and the new particle is placed at fresh parking. -/
theorem exists_phaseZero_birth_uniform_threshold {palette : Finset (Box 3)} (hpalette : TwoAxisCondition palette)
    : ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ palette, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∀ (a g Q : ℕ) (_ha : 0 < a) (base : HalfOpenLatticeBox 2)
      (source : Boundary a) (c : Inventory M) (old : Site 2),
      C ≤ (M : ℕ) → C ≤ a → 6 * C ≤ g → source.anchors.card ≤ Q →
      IsSparse M base (relationGap Q a (M : ℕ) g) g source → source.inventory M = c →
      (∀ j, (relationWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j) →
      ∃ target : Boundary a, target.inventory M = c + inventoryAtom M (anchorAtHeight old 0) ∧
        IsSparse M base (relationGap Q a (M : ℕ) g) g target ∧ target.anchors.card = source.anchors.card + 1 ∧
        ∀ start : ℤ, ∃ (H : ℕ) (U : Boundary a), PositiveBoundaryStage palette base.finsetCells source U ∅ start H ∧
          PhaseMatched (M : ℕ) U target ∧ U.inventory M = c + inventoryAtom M (anchorAtHeight old 0) ∧
          ContextReplacement (Replacement palette M) (source.inventory M) (U.inventory M) ∧
          (M : ℕ) ∣ H ∧ 0 < H ∧ H ≤ 88 * (M : ℕ) ^ 3 + 4 * (M : ℕ) := by
  let sizes : Box 2 := fun _ => 1
  let I : Finset (Offset sizes) := Finset.univ
  obtain ⟨E⟩ := exists_peelingOrder I (0 : Fin 2)
  obtain ⟨Ct, _, htransfer⟩ := exists_dense_context_transfer_uniform_threshold (occupied := I) (axis := (0 : Fin 2)) hpalette
  obtain ⟨Cz, _, hzero⟩ := exists_realized_phaseZero_uniform_threshold hpalette
  let C := Ct + Cz + 1
  have hCt : Ct ≤ C := by dsimp [C]; omega
  have hCz : Cz ≤ C := by dsimp [C]; omega
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro M hM a g Q ha base source c old hCM hCa hg hCount hSparse hInv hBase
  let gap := relationGap Q a (M : ℕ) g
  let height : Offset sizes → ℕ := fun _ => (M : ℕ)
  have hsize : ∀ j, (sizes j : ℕ) ≤ (M : ℕ) := fun _ => M.pos
  have hIP : I.card ≤ (M : ℕ) ^ 2 := occupied_card_le_period_square (M : ℕ) sizes I hsize
  have hW := workspace_uniform_bound a gap (M : ℕ) M.pos sizes (0 : Fin 2) hsize
  let T₀ := a * (M : ℕ) + max a gap + a + (M : ℕ)
  have haT : a ≤ T₀ := by dsimp [T₀]; have := hW.1; omega
  have hGap := relationGap_spec Q a (M : ℕ) g
  have hWidths := relationWidth_spec Q a (M : ℕ) g
  have hLayoutBase (j : Fin 2) : (layoutWidth Q ((M : ℕ) ^ 2) T₀ (M : ℕ) gap g (a * (M : ℕ)) a : ℤ) ≤
      base.upper j - base.lower j := by
    have hcut : (layoutWidth Q ((M : ℕ) ^ 2) T₀ (M : ℕ) gap g (a * (M : ℕ)) a : ℤ) ≤ relationWidth Q a (M : ℕ) g := by
      exact_mod_cast hWidths.1
    exact hcut.trans (hBase j)
  obtain ⟨p, K, hres, G⟩ := exists_protected_relation_layout E base C a (M : ℕ) g gap Q ((M : ℕ) ^ 2)
    T₀ (a * (M : ℕ)) source M.pos ha old hCM hCa hg hGap.1 hGap.2.1 hCount hIP haT hW.1 hW.2.2 hW.2.1
    hSparse.margin hSparse.separated hLayoutBase
  have hFixH : ∀ u ∈ source.anchors, source.height u ≤ 4 * (M : ℕ) := by
    intro u hu
    have := hSparse.height u hu
    omega
  have hh : ∀ o ∈ I, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ) :=
    fun _ _ => ⟨le_rfl, by have := M.pos; dsimp [height]; omega⟩
  obtain ⟨T, hTd, hTs, hTdur⟩ := htransfer M hM E K ha source height base g (Q + (M : ℕ) ^ 2 + 1)
    (a * (M : ℕ)) (G.mono hCt) (4 * (M : ℕ)) (dvd_mul_left _ _) le_rfl hh hFixH (offset_univ_card_pos sizes)
  let parked := parkedBoundary E K ha height I.card
  have hFB : Disjoint source.footprints parked.footprints := G.fixed_disjoint_parkedBoundary ha height I.card
  have hTs' : T.sparse = source.append parked hFB := hTs
  have hParkInv : parked.inventory M = inventoryAtom M (anchorAtHeight old 0) :=
    (parkedBoundary_inventory_phaseZero M rfl G ha rfl).trans (phaseZero_modEq M p old hres)
  have hTargetInv : T.sparse.inventory M = c + inventoryAtom M (anchorAtHeight old 0) := by
    rw [hTs', Boundary.append_inventory source parked ha M hFB, hParkInv, hInv]
  have hCross : ∀ u ∈ parked.anchors, ∀ v ∈ source.anchors,
      (square a u).SeparatedBy (square a v) (gap : ℤ) := by
    intro u hu v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact G.parkingSeparated i v hv
  have hTargetSparse : IsSparse M base gap g T.sparse := by
    rw [hTs']
    exact hSparse.append (parked_sparse G ha height hh) hFB hCross
  have hParkCard : parked.anchors.card = I.card := by
    change ((parkedIndices I I.card).map _).card = I.card
    rw [Finset.card_map, parkedIndices_card _ le_rfl]
  have hIcard : I.card = 1 := by simp [I, sizes, Offset]
  have hTargetCard : T.sparse.anchors.card = source.anchors.card + 1 := by
    rw [hTs']
    change (source.anchors ∪ parked.anchors).card = source.anchors.card + 1
    rw [Finset.card_union_of_disjoint (source.anchor_disjoint parked ha hFB), hParkCard, hIcard]
  have hcSingle : Disjoint source.footprints (Boundary.single a p (M : ℕ)).footprints := by
    rw [Boundary.single_footprints]
    simpa only [sizes, unit_macroGridBox] using G.fixed_disjoint_carrier
  have hcMacro : Disjoint source.footprints (Boundary.ofMacroGrid p a ha sizes (M : ℕ)).footprints := by
    rw [Boundary.macro_footprints, unit_macroGridBox]
    simpa only [Boundary.single_footprints] using hcSingle
  have hTmatch : PhaseMatched (M : ℕ) T.dense (source.append (Boundary.single a p (M : ℕ)) hcSingle) := by
    have hm : PhaseMatched (M : ℕ) T.dense (source.append (Boundary.ofMacroGrid p a ha sizes (M : ℕ)) hcMacro) := by
      rw [hTd]
      exact full_dense_phase_macro (G.mono hCt) ha (M : ℕ) hcMacro
    exact hm.trans ((DenseContextMovies.agrees_append_right source (macro_unit_agrees_single p a ha (M : ℕ))
      hcMacro hcSingle).phaseMatched _)
  have hGeom : StageGeometry C base source.anchors (square a) (square a p) := by
    have hg' := primitive_geometry G ha height M.pos
    simpa only [sizes, unit_macroGridBox] using hg'
  have hFits : source.Fits base.finsetCells (4 * (M : ℕ)) :=
    fun u hu => ⟨hFixH u hu, DenseContextMovies.square_subset_of_margin (hSparse.margin u hu)⟩
  refine ⟨T.sparse, hTargetInv, hTargetSparse, hTargetCard, ?_⟩
  intro start
  obtain ⟨hBirth, _⟩ := hzero M hM base a source p T hcSingle (hGeom.mono hCz) (hCz.trans hCa) (hCz.trans hCM)
    hFits hTmatch start
  rw [phaseZero_modEq M p old hres] at hBirth
  obtain ⟨R, hRi, hRp, hRc⟩ := hBirth
  have hPos : PositiveBoundaryStage palette base.finsetCells source R.output ∅ start (4 * (M : ℕ) + T.duration) := by
    simpa only [hRi] using R.positive
  have hContext : ContextReplacement (Replacement palette M) (source.inventory M) (R.output.inventory M) := by
    simpa only [hRi] using hRc
  have hTdBound : T.duration ≤ 24 * (M : ℕ) ^ 3 := by rw [hTdur]; exact movie_duration_le_period_cube _ _ hIP
  exact ⟨_, R.output, hPos, hRp, (phase_inventory_eq M hRp).trans hTargetInv, hContext,
    dvd_add (dvd_mul_left _ _) T.period, by have := M.pos; omega, by omega⟩



end ContinuousRectangleTilings.SparseRelationRealization


