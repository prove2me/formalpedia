-- Prove2me | Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
-- name    : RectangleTilingsBoundaryReflection
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:32:23.043963+00:00
-- url     : https://prove2.me/theorems/df995068-d507-5ec0-ba41-effee4652678
-- title:
--   RectangleTilingsBoundaryReflection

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
import Definitions.hex_bb.hex_af.Def_RectangleTilingsMacroReflection
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary

/-! Reflected particle stages preserve literal heights and original tile types. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem reflectRegion_subset {d : ℕ} (axis : Fin d) (c : ℤ) {U V : Finset (Site d)} (h : U ⊆ V) :
    reflectRegion axis c U ⊆ reflectRegion axis c V := by
  intro u hu
  exact (mem_reflectRegion axis c V u).mpr (h ((mem_reflectRegion axis c U u).mp hu))

theorem reflectRegion_disjoint {d : ℕ} (axis : Fin d) (c : ℤ) {U V : Finset (Site d)} (h : Disjoint U V) :
    Disjoint (reflectRegion axis c U) (reflectRegion axis c V) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact Finset.disjoint_left.mp h ((mem_reflectRegion _ _ _ _).mp hu) ((mem_reflectRegion _ _ _ _).mp hv)

theorem reflectRegion_biUnion {d : ℕ} {ι : Type*} (axis : Fin d) (c : ℤ)
    (I : Finset ι) (U : ι → Finset (Site d)) :
    reflectRegion axis c (I.biUnion U) = I.biUnion fun i => reflectRegion axis c (U i) := by
  ext u
  simp only [mem_reflectRegion, Finset.mem_biUnion]

namespace ParticleBoundaryStages

open SparseDetours

def reflectAnchorEquiv (a : ℕ) (axis : Fin 2) (c : ℤ) : Site 2 ≃ Site 2 :=
  reflectSiteEquiv axis (c + 1 - (a : ℤ))

theorem square_reflect_eq (a : ℕ) (p : Site 2) (axis : Fin 2) (c : ℤ) :
    (square a p).reflect axis c = square a (reflectAnchorEquiv a axis c p) := by
  apply HalfOpenLatticeBox.ext <;> funext i
  · by_cases hi : i = axis
    · subst i
      simp [square, HalfOpenLatticeBox.reflect, reflectAnchorEquiv, reflectSiteEquiv, reflectSite]
      ring
    · simp [square, HalfOpenLatticeBox.reflect, reflectAnchorEquiv, reflectSiteEquiv,
        reflectSite, Function.update_of_ne hi]
  · by_cases hi : i = axis
    · subst i
      simp [square, HalfOpenLatticeBox.reflect, reflectAnchorEquiv, reflectSiteEquiv, reflectSite]
      ring
    · simp [square, HalfOpenLatticeBox.reflect, reflectAnchorEquiv, reflectSiteEquiv,
        reflectSite, Function.update_of_ne hi]

def Boundary.reflect {a : ℕ} (S : Boundary a) (axis : Fin 2) (c : ℤ) : Boundary a :=
  Boundary.ofIndexed a S.anchors (reflectAnchorEquiv a axis c).toEmbedding S.height
    (by
      intro p hp q hq hne
      change Disjoint (square a (reflectAnchorEquiv a axis c p)).finsetCells
        (square a (reflectAnchorEquiv a axis c q)).finsetCells
      rw [← square_reflect_eq, ← square_reflect_eq, ← reflectRegion_box, ← reflectRegion_box]
      exact reflectRegion_disjoint axis c (S.disjoint hp hq hne))

@[simp] theorem Boundary.reflect_height {a : ℕ} (S : Boundary a) (axis : Fin 2) (c : ℤ) (p : Site 2) :
    (S.reflect axis c).height (reflectAnchorEquiv a axis c p) = S.height p :=
  Boundary.ofIndexed_height _ _ _ _ _ _

theorem Boundary.reflect_fits {a H : ℕ} {S : Boundary a} {base : Finset (Site 2)}
    (hS : S.Fits base H) (axis : Fin 2) (c : ℤ) :
    (S.reflect axis c).Fits (reflectRegion axis c base) H := by
  apply Boundary.ofIndexed_fits
  intro p hp
  refine ⟨(hS p hp).1, ?_⟩
  change (square a (reflectAnchorEquiv a axis c p)).finsetCells ⊆ reflectRegion axis c base
  rw [← square_reflect_eq, ← reflectRegion_box]
  exact reflectRegion_subset axis c (hS p hp).2
private theorem Boundary.reflect_prisms {a : ℕ} (S : Boundary a) (axis : Fin 2) (c : ℤ)
    (bottom : ℕ → ℤ) (len : ℕ → ℕ) :
    (S.reflect axis c).anchors.biUnion (fun p => tailPrismCells
      (bottom ((S.reflect axis c).height p)) (len ((S.reflect axis c).height p)) (square a p).finsetCells) =
      reflectRegion axis.succ c (S.anchors.biUnion (fun p =>
        tailPrismCells (bottom (S.height p)) (len (S.height p)) (square a p).finsetCells)) := by
  rw [reflectRegion_biUnion]
  have hp (p : Site 2) :
      reflectRegion axis.succ c (tailPrismCells (bottom (S.height p)) (len (S.height p)) (square a p).finsetCells) =
        tailPrismCells (bottom (S.height p)) (len (S.height p))
          (square a (reflectAnchorEquiv a axis c p)).finsetCells := by
    rw [reflectRegion_tailPrism, reflectRegion_box, square_reflect_eq]
  ext u
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hu⟩
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_map.mp hq
    refine ⟨p, hpS, ?_⟩
    change u ∈ tailPrismCells
      (bottom ((S.reflect axis c).height (reflectAnchorEquiv a axis c p)))
      (len ((S.reflect axis c).height (reflectAnchorEquiv a axis c p)))
      (square a (reflectAnchorEquiv a axis c p)).finsetCells at hu
    rwa [hp p, ← Boundary.reflect_height S axis c p]
  · rintro ⟨p, hpS, hu⟩
    refine ⟨reflectAnchorEquiv a axis c p, Finset.mem_map.mpr ⟨p, hpS, rfl⟩, ?_⟩
    rw [Boundary.reflect_height]
    rwa [← hp p]

theorem Boundary.reflect_prefix {a : ℕ} (S : Boundary a) (axis : Fin 2) (c start : ℤ) :
    (S.reflect axis c).prefix start = reflectRegion axis.succ c (S.prefix start) :=
  S.reflect_prisms axis c (fun _ => start) id

theorem Boundary.reflect_tail {a : ℕ} (S : Boundary a) (axis : Fin 2) (c start : ℤ) (H : ℕ) :
    (S.reflect axis c).tail start H = reflectRegion axis.succ c (S.tail start H) :=
  S.reflect_prisms axis c (fun h => start + (h : ℤ)) (fun h => H - h)

theorem PositiveBoundaryStage.reflect {a H : ℕ} {P : Finset (Box 3)} {base : Finset (Site 2)}
    {S T : Boundary a} {holes : Finset (Site 3)} {start : ℤ}
    (h : PositiveBoundaryStage P base S T holes start H) (axis : Fin 2) (c : ℤ) :
    PositiveBoundaryStage P (reflectRegion axis c base) (S.reflect axis c) (T.reflect axis c)
      (reflectRegion axis.succ c holes) start H := by
  refine ⟨Boundary.reflect_fits h.inputFits axis c, Boundary.reflect_fits h.outputFits axis c,
    ?_, ?_, ?_, ?_⟩
  · have hs := reflectRegion_subset axis.succ c h.extraSubset
    rwa [reflectRegion_tailPrism] at hs
  · rw [Boundary.reflect_prefix, Boundary.reflect_tail]
    exact reflectRegion_disjoint axis.succ c h.reservesDisjoint
  · rw [Boundary.reflect_prefix, Boundary.reflect_tail, ← reflectRegion_union]
    exact reflectRegion_disjoint axis.succ c h.extrasDisjoint
  · have ht := h.tile.reflect axis.succ c
    unfold stageRegion at ht ⊢
    rwa [reflectRegion_sdiff, reflectRegion_tailPrism, reflectRegion_union, reflectRegion_union,
      ← Boundary.reflect_prefix, ← Boundary.reflect_tail] at ht

end ParticleBoundaryStages

end ContinuousRectangleTilings


