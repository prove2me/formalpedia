-- Prove2me | Definitions.hex_af.hex_cd.Def_RectangleTilingsPreparedParticleReplacement
-- name    : RectangleTilingsPreparedParticleReplacement
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:26:43.971676+00:00
-- url     : https://prove2.me/theorems/afcd1152-543f-5cd5-8149-ea3ddbf126b9
-- title:
--   RectangleTilingsPreparedParticleReplacement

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
import Definitions.hex_69.hex_3b.Def_RectangleTilingsNeutralParticleStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_2b.hex_5a.Def_RectangleTilingsTileReplacementStages
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_27.hex_35.Def_RectangleTilingsPlacedParticleCharge
import Definitions.hex_a2.hex_b0.Def_RectangleTilingsParticleStages
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-!
# Prepared particle replacements as joinable stages

Tile-packet stages expose exact finite boundary inventories. Each input
and output is physically placed and disjoint from the stable context
before the primitive stage is used.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle

open ParticleBoundaryStages SparseDetourStages SparseDetours

private theorem packet_footprint_subset_and_disjoint {a C : ℕ}
    {base F : HalfOpenLatticeBox 2} {stable : Boundary a}
    (hG : StageGeometry C base stable.anchors (square a) F) :
    F.finsetCells ⊆ base.finsetCells ∧ Disjoint stable.footprints F.finsetCells := by
  constructor
  · intro u hu
    apply (base.mem_finsetCells_iff u).mpr
    intro i
    have h := (F.mem_finsetCells_iff u).mp hu i
    have hg : F.IsNestedIn base := hG.nested none (by simp [holeTags])
    exact ⟨(hg i).1.trans h.1, h.2.trans_le (hg i).2.2⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hpu⟩ := Finset.mem_biUnion.mp hu
    have hg : F.SeparatedBy (square a p) (6 * (C : ℤ)) :=
      hG.separated none (by simp [holeTags]) (some p) (by simpa [holeTags] using hp) (by simp)
    exact Finset.disjoint_left.mp (hg.disjoint_finsetCells (by positivity)) hv hpu

/-- An aligned upward packet update has disjoint input and output reserves,
positive tiling, and explicitly composed actual boundary inventories. -/
theorem certify_macro_upward_stage {P : Finset (Box 3)} {a H : ℕ} (ha : 0 < a)
    (base : HalfOpenLatticeBox 2) (stable : Boundary a) (sizes : Box 2) (p : Site 2)
    (start : ℤ) (b c : ℕ) (hbc : b ≤ c) (hcH : c ≤ H)
    (hstable : stable.Fits base.finsetCells H)
    (hfoot : (macroGridBox p a sizes).finsetCells ⊆ base.finsetCells)
    (hgap : Disjoint stable.footprints (macroGridBox p a sizes).finsetCells)
    (hpos : FiniteRegionTiling P
      (region base.finsetCells stable.footprints (macroGridBox p a sizes).finsetCells
        (macroGridBox p a sizes).finsetCells start H b (H - c))) :
    let A := Boundary.ofMacroGrid p a ha sizes b
    let B := Boundary.ofMacroGrid p a ha sizes c
    ∃ hi : Disjoint stable.footprints A.footprints,
      ∃ ho : Disjoint stable.footprints B.footprints,
      let S := stable.append A hi
      let T := stable.append B ho
      S.Fits base.finsetCells H ∧ T.Fits base.finsetCells H ∧
      Disjoint (S.prefix start) (T.tail start H) ∧
      FiniteRegionTiling P (stageRegion base.finsetCells S T ∅ start H) ∧
      ∀ M : ℕ+, S.inventory M = stable.inventory M + (Boundary.ofMacroGrid p a ha sizes b).inventory M ∧
        T.inventory M = stable.inventory M + (Boundary.ofMacroGrid p a ha sizes c).inventory M := by
  let A := Boundary.ofMacroGrid p a ha sizes b
  let B := Boundary.ofMacroGrid p a ha sizes c
  let F := (macroGridBox p a sizes).finsetCells
  have hA : A.footprints = F := Boundary.macro_footprints _ _ _ _ _
  have hB : B.footprints = F := Boundary.macro_footprints _ _ _ _ _
  have hgapA : Disjoint stable.footprints A.footprints := hA ▸ hgap
  have hgapB : Disjoint stable.footprints B.footprints := hB ▸ hgap
  let S := stable.append A hgapA
  let T := stable.append B hgapB
  refine ⟨hgapA, hgapB, ?_, ?_, ?_, ?_, ?_⟩
  · exact Boundary.fits_append ha hgapA hstable (Boundary.fits_of_footprints (hA ▸ hfoot)
      (fun _ _ => hbc.trans hcH))
  · exact Boundary.fits_append ha hgapB hstable
      (Boundary.fits_of_footprints (hB ▸ hfoot) (fun _ _ => hcH))
  · apply Boundary.prefix_tail_disjoint_of_order S T start H rfl
    intro u _
    change (if u ∈ stable.anchors then stable.height u else b) ≤
      (if u ∈ stable.anchors then stable.height u else c)
    split <;> simp_all
  · have hi := A.prefix_constant start b (fun _ _ => rfl)
    have ho := B.tail_constant start H c (fun _ _ => rfl)
    rw [hA] at hi
    have he : start + (H : ℤ) - ((H - c : ℕ) : ℤ) = start + (c : ℤ) := by
      rw [Nat.cast_sub hcH]
      ring
    rw [hB, ← he] at ho
    rw [stageRegion_eq_stable_and_active ha _ _ _ stable A B start H b (H - c)
      hgapA hgapB (fun u hu => (hstable u hu).1) hi ho, Finset.sdiff_empty]
    exact hpos
  · intro M
    exact ⟨stable.append_inventory A ha M hgapA, stable.append_inventory B ha M hgapB⟩

/-- At a prepared arena, either orientation of the original tile rule is
an actual joinable stage with the designated fixed context and packet. -/
theorem exists_prepared_tileBoundaryStage_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (base : HalfOpenLatticeBox 2) (a : ℕ) (ha : 0 < a)
      (stable : Boundary a) (R : ↥P) (p : Site 2) (start z : ℤ),
      let F := updatePacketFootprint R.val a p
      let H := 4 * (M : ℕ)
      let n := (R.val 0 : ℕ)
      let certify (x y : Inventory M) :=
        ∃ b c : ℕ, (M : ℕ) ≤ b ∧ b ≤ c ∧ c < 3 * (M : ℕ) ∧
          let A := Boundary.ofMacroGrid p a ha (tailBox R.val) b
          let B := Boundary.ofMacroGrid p a ha (tailBox R.val) c
          ∃ hi : Disjoint stable.footprints A.footprints,
            ∃ ho : Disjoint stable.footprints B.footprints,
            let S := stable.append A hi
            let T := stable.append B ho
            S.Fits base.finsetCells H ∧ T.Fits base.finsetCells H ∧
            Disjoint (S.prefix start) (T.tail start H) ∧
            FiniteRegionTiling P (stageRegion base.finsetCells S T ∅ start H) ∧
            S.inventory M = stable.inventory M + x ∧ T.inventory M = stable.inventory M + y
      StageGeometry C base stable.anchors (square a) F → C ≤ a →
      Nat.ModEq (M : ℕ) a 1 → stable.Fits base.finsetCells H →
      certify (tilePacket M R.val p z) (tilePacket M R.val p (z + (n : ℤ))) ∧
      certify (tilePacket M R.val p (z + (n : ℤ))) (tilePacket M R.val p z) := by
  obtain ⟨C, hC, htile⟩ := exists_tileReplacementStage_threshold hP M hM
  refine ⟨C, hC, ?_⟩
  intro base a ha stable R p start z
  dsimp only
  intro hG hCa hphase hstable
  obtain ⟨hfoot, hgap⟩ := packet_footprint_subset_and_disjoint hG
  obtain ⟨hf, hr⟩ := htile base stable.anchors (square a) R p a start z hG hCa hphase
  have hcert (x y : Inventory M) (b c : ℕ) (hbc : b ≤ c) (hc : c < 3 * (M : ℕ))
      (hin : physicalTilePacketInventory M R.val p a b = x)
      (hout : physicalTilePacketInventory M R.val p a c = y)
      (ht : FiniteRegionTiling P (region base.finsetCells stable.footprints
        (updatePacketFootprint R.val a p).finsetCells (updatePacketFootprint R.val a p).finsetCells
        start (4 * (M : ℕ)) b (4 * (M : ℕ) - c))) :
      let A := Boundary.ofMacroGrid p a ha (tailBox R.val) b
      let B := Boundary.ofMacroGrid p a ha (tailBox R.val) c
      ∃ hi : Disjoint stable.footprints A.footprints,
        ∃ ho : Disjoint stable.footprints B.footprints,
        let S := stable.append A hi
        let T := stable.append B ho
        S.Fits base.finsetCells (4 * (M : ℕ)) ∧ T.Fits base.finsetCells (4 * (M : ℕ)) ∧
        Disjoint (S.prefix start) (T.tail start (4 * (M : ℕ))) ∧
        FiniteRegionTiling P (stageRegion base.finsetCells S T ∅ start (4 * (M : ℕ))) ∧
        S.inventory M = stable.inventory M + x ∧ T.inventory M = stable.inventory M + y := by
    obtain ⟨hi, ho, hS, hT, hdis, hpos, hstates⟩ :=
      certify_macro_upward_stage ha base stable (tailBox R.val) p start b c hbc (by omega)
        hstable hfoot hgap ht
    have he := hstates M
    rw [Boundary.macro_inventory, Boundary.macro_inventory] at he
    change _ = stable.inventory M + physicalTilePacketInventory M R.val p a b ∧
      _ = stable.inventory M + physicalTilePacketInventory M R.val p a c at he
    rw [hin, hout] at he
    exact ⟨hi, ho, hS, hT, hdis, hpos, he⟩
  obtain ⟨bf, cf, hbf, hbcf, hcf, hfin, hfout, hfpos⟩ := hf
  obtain ⟨br, cr, hbr, hbcr, hcr, hrin, hrout, hrpos⟩ := hr
  exact ⟨⟨bf, cf, hbf, hbcf, hcf, hcert _ _ bf cf hbcf hcf hfin hfout hfpos⟩,
    ⟨br, cr, hbr, hbcr, hcr, hcert _ _ br cr hbcr hcr hrin hrout hrpos⟩⟩

end ContinuousRectangleTilings.TypedParticle


