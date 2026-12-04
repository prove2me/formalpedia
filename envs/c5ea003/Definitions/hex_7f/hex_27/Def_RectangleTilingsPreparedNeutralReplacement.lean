-- Prove2me | Definitions.hex_7f.hex_27.Def_RectangleTilingsPreparedNeutralReplacement
-- name    : RectangleTilingsPreparedNeutralReplacement
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:32:06.506191+00:00
-- url     : https://prove2.me/theorems/7f271f4b-565a-5dc5-b85f-0cf6db7d4fb6
-- title:
--   RectangleTilingsPreparedNeutralReplacement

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
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_af.hex_cd.Def_RectangleTilingsPreparedParticleReplacement
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-! # Prepared positive neutral replacements on literal boundaries -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle

open ParticleBoundaryStages SparseDetourStages SparseDetours
open scoped Classical

/-- A primitive with physical boundary states and exact inventory
readback in its unchanged context. -/
structure ReplacementStage (P : Finset (Box 3)) (M : ℕ+) {a : ℕ}
    (base : Finset (Site 2)) (stable : Boundary a) (x y : Inventory M)
    (start : ℤ) (H : ℕ) where
  input : Boundary a
  output : Boundary a
  positive : PositiveBoundaryStage P base input output ∅ start H
  inputInventory : input.inventory M = stable.inventory M + x
  outputInventory : output.inventory M = stable.inventory M + y

theorem ReplacementStage.contextReplacement {P : Finset (Box 3)} {M : ℕ+} {a : ℕ}
    {base : Finset (Site 2)} {stable : Boundary a} {x y : Inventory M} {start : ℤ} {H : ℕ}
    (S : ReplacementStage P M base stable x y start H)
    (h : Replacement P M x y ∨ Replacement P M y x) :
    ContextReplacement (Replacement P M) (S.input.inventory M) (S.output.inventory M) :=
  ⟨stable.inventory M, x, y, h, S.inputInventory, S.outputInventory⟩

theorem packet_geometry_readback {a C : ℕ} {base F : HalfOpenLatticeBox 2}
    {stable : Boundary a} (hG : StageGeometry C base stable.anchors (square a) F) :
    F.finsetCells ⊆ base.finsetCells ∧ Disjoint stable.footprints F.finsetCells := by
  constructor
  · intro u hu
    apply (base.mem_finsetCells_iff u).mpr
    intro j
    have h := (F.mem_finsetCells_iff u).mp hu j
    have hg : F.IsNestedIn base := hG.nested none (by simp [holeTags])
    exact ⟨(hg j).1.trans h.1, h.2.trans_le (hg j).2.2⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hpu⟩ := Finset.mem_biUnion.mp hu
    have hg : F.SeparatedBy (square a p) (6 * (C : ℤ)) :=
      hG.separated none (by simp [holeTags]) (some p) (by simpa [holeTags] using hp) (by simp)
    exact Finset.disjoint_left.mp (hg.disjoint_finsetCells (by positivity)) hv hpu

private theorem prefix_tail_disjoint_of_footprints {a : ℕ} (S T : Boundary a)
    (h : Disjoint S.footprints T.footprints) (start : ℤ) (H : ℕ) :
    Disjoint (S.prefix start) (T.tail start H) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨p, hp, hpu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨q, hq, hqu⟩ := Finset.mem_biUnion.mp hv
  exact Finset.disjoint_left.mp h
    (Finset.mem_biUnion.mpr ⟨p, hp, ((mem_tailPrismCells _ _ _ u).mp hpu).2.2⟩)
    (Finset.mem_biUnion.mpr ⟨q, hq, ((mem_tailPrismCells _ _ _ u).mp hqu).2.2⟩)

theorem Boundary.append_empty_agrees {a : ℕ} (S : Boundary a)
    (hd : Disjoint S.footprints (Boundary.empty a).footprints) :
    (S.append (Boundary.empty a) hd).Agrees S := by
  refine ⟨by simp [Boundary.append, Boundary.empty], ?_⟩
  intro p hp
  have hp' : p ∈ S.anchors := by simpa [Boundary.append, Boundary.empty] using hp
  simp only [Boundary.append, if_pos hp']

/-- Turn the two literal neutral-carrier tilings into actual birth and
death stages. The empty active boundary is represented by `stable`
itself; no height-zero particles are added. -/
theorem certify_neutral_boundary_stages {P : Finset (Box 3)} {a H height : ℕ}
    (ha : 0 < a) (base F : HalfOpenLatticeBox 2) (stable active : Boundary a)
    (start : ℤ) (hheight : height ≤ H)
    (hstable : stable.Fits base.finsetCells H)
    (hfoot : active.footprints = F.finsetCells) (hsub : F.finsetCells ⊆ base.finsetCells)
    (hgap : Disjoint stable.footprints F.finsetCells)
    (hconstant : ∀ p ∈ active.anchors, active.height p = height)
    (hbirth : FiniteRegionTiling P (region base.finsetCells stable.footprints
      F.finsetCells F.finsetCells start H 0 (H - height)))
    (hdeath : FiniteRegionTiling P (region base.finsetCells stable.footprints
      F.finsetCells F.finsetCells start H height 0)) :
    ∃ hc : Disjoint stable.footprints active.footprints,
      PositiveBoundaryStage P base.finsetCells stable (stable.append active hc) ∅ start H ∧
      PositiveBoundaryStage P base.finsetCells (stable.append active hc) stable ∅ start H ∧
      ∀ M : ℕ+, (stable.append active hc).inventory M = stable.inventory M + active.inventory M := by
  have hc : Disjoint stable.footprints active.footprints := hfoot ▸ hgap
  have hempty : Disjoint stable.footprints (Boundary.empty a).footprints := by
    rw [Boundary.empty_footprints]
    simp
  have he := Boundary.append_empty_agrees stable hempty
  have hfit : (stable.append active hc).Fits base.finsetCells H :=
    Boundary.fits_append ha hc hstable (Boundary.fits_of_footprints (hfoot ▸ hsub)
      (fun p hp => (hconstant p hp).trans_le hheight))
  have hfront : active.prefix start = tailPrismCells start height F.finsetCells := by
    rw [Boundary.prefix_constant active start height hconstant, hfoot]
  have hback : active.tail start H =
      tailPrismCells (start + (H : ℤ) - ((H - height : ℕ) : ℤ)) (H - height) F.finsetCells := by
    rw [Boundary.tail_constant active start H height hconstant, hfoot, Nat.cast_sub hheight]
    congr 1
    ring
  have hzeroFront : (Boundary.empty a).prefix start = tailPrismCells start 0 F.finsetCells := by
    rw [Boundary.empty_prefix, tailPrismCells_zero]
  have hzeroBack : (Boundary.empty a).tail start H =
      tailPrismCells (start + (H : ℤ) - (0 : ℤ)) 0 F.finsetCells := by
    rw [Boundary.empty_tail, tailPrismCells_zero]
  have hbirthRegion := stageRegion_eq_stable_and_active ha base.finsetCells F.finsetCells F.finsetCells
    stable (Boundary.empty a) active start H 0 (H - height) hempty hc
    (fun p hp => (hstable p hp).1) hzeroFront hback ∅
  have hdeathRegion := stageRegion_eq_stable_and_active ha base.finsetCells F.finsetCells F.finsetCells
    stable active (Boundary.empty a) start H height 0 hc hempty
    (fun p hp => (hstable p hp).1) hfront hzeroBack ∅
  have hbirth' : FiniteRegionTiling P
      (stageRegion base.finsetCells stable (stable.append active hc) ∅ start H) := by
    have heq : stageRegion base.finsetCells stable (stable.append active hc) ∅ start H =
        region base.finsetCells stable.footprints F.finsetCells F.finsetCells start H 0 (H - height) := by
      simpa only [stageRegion, he.prefix, Finset.sdiff_empty] using hbirthRegion
    rwa [heq]
  have hdeath' : FiniteRegionTiling P
      (stageRegion base.finsetCells (stable.append active hc) stable ∅ start H) := by
    have heq : stageRegion base.finsetCells (stable.append active hc) stable ∅ start H =
        region base.finsetCells stable.footprints F.finsetCells F.finsetCells start H height 0 := by
      simpa only [stageRegion, he.tail, Finset.sdiff_empty] using hdeathRegion
    rwa [heq]
  refine ⟨hc, ⟨hstable, hfit, Finset.empty_subset _, ?_, by simp, hbirth'⟩,
    ⟨hfit, hstable, Finset.empty_subset _, ?_, by simp, hdeath'⟩,
    fun M => stable.append_inventory active ha M hc⟩
  · rw [stable.tail_append active ha hc]
    exact Finset.disjoint_union_right.mpr ⟨stable.prefix_tail_disjoint start H,
      prefix_tail_disjoint_of_footprints stable active hc start H⟩
  · rw [stable.prefix_append active ha hc]
    exact Finset.disjoint_union_left.mpr ⟨stable.prefix_tail_disjoint start H,
      prefix_tail_disjoint_of_footprints active stable hc.symm start H⟩







end ContinuousRectangleTilings.TypedParticle


