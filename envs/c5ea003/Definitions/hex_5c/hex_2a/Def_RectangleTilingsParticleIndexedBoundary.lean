-- Prove2me | Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
-- name    : RectangleTilingsParticleIndexedBoundary
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:30:35.789395+00:00
-- url     : https://prove2.me/theorems/5c2ac3e0-6269-5c34-8ae7-a8c704bf662f
-- title:
--   RectangleTilingsParticleIndexedBoundary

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
import Definitions.hex_74.hex_1f.Def_RectangleTilingsSparseParticleBoundaryMotion
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_27.hex_35.Def_RectangleTilingsPlacedParticleCharge
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid

/-!
# Indexed physical boundaries

Anchor embeddings give a literal boundary with the height prescribed
at each occupied index. Alternate layouts can be compared on those
occupied supports.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open SparseDetours
open scoped Classical

def Boundary.ofIndexed {ι : Type*} (a : ℕ) (I : Finset ι) (pos : ι ↪ Site 2) (height : ι → ℕ)
    (hd : (I : Set ι).PairwiseDisjoint fun i => (square a (pos i)).finsetCells) : Boundary a where
  anchors := I.map pos
  height p := if hp : ∃ i, pos i = p then height hp.choose else 0
  disjoint := by
    intro u hu v hv hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
    exact hd hi hj (fun he => hne (congrArg pos he))

@[simp] theorem Boundary.ofIndexed_height {ι : Type*} (a : ℕ) (I : Finset ι)
    (pos : ι ↪ Site 2) (h : ι → ℕ) (hd : (I : Set ι).PairwiseDisjoint fun i => (square a (pos i)).finsetCells)
    (i : ι) :
    (Boundary.ofIndexed a I pos h hd).height (pos i) = h i := by
  let he : ∃ j, pos j = pos i := ⟨i, rfl⟩
  change (if hj : ∃ j, pos j = pos i then h hj.choose else 0) = h i
  rw [dif_pos he]
  exact congrArg h (pos.injective he.choose_spec)

theorem Boundary.ofIndexed_footprints {ι : Type*} (a : ℕ) (I : Finset ι) (pos : ι ↪ Site 2)
    (h : ι → ℕ) (hd : (I : Set ι).PairwiseDisjoint fun i => (square a (pos i)).finsetCells) :
    (Boundary.ofIndexed a I pos h hd).footprints = I.biUnion fun i => (square a (pos i)).finsetCells := by
  ext u
  simp only [Boundary.footprints, Boundary.ofIndexed, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hu⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
    exact ⟨i, hi, hu⟩
  · rintro ⟨i, hi, hu⟩
    exact ⟨pos i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, hu⟩

theorem Boundary.ofIndexed_fits {ι : Type*} {a H : ℕ} {I : Finset ι} {pos : ι ↪ Site 2}
    {h : ι → ℕ} {hd : (I : Set ι).PairwiseDisjoint fun i => (square a (pos i)).finsetCells}
    {base : Finset (Site 2)}
    (hfit : ∀ i ∈ I, h i ≤ H ∧ (square a (pos i)).finsetCells ⊆ base) :
    (Boundary.ofIndexed a I pos h hd).Fits base H := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
  rw [Boundary.ofIndexed_height]
  exact hfit i hi

theorem Boundary.ofIndexed_inventory {ι : Type*} (a : ℕ) (I : Finset ι)
    (pos : ι ↪ Site 2) (h : ι → ℕ)
    (hd : (I : Set ι).PairwiseDisjoint fun i => (square a (pos i)).finsetCells) (M : ℕ+) :
    (Boundary.ofIndexed a I pos h hd).inventory M =
      TypedParticle.placedInventory M I (fun i => ⟨pos i, h i⟩) := by
  simp only [Boundary.inventory, TypedParticle.placedInventory_eq_sum]
  change (∑ p ∈ I.map pos, _) = _
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  rw [Boundary.ofIndexed_height]



/-- The relative type function only matters on the occupied anchors. -/
def Boundary.Agrees {a : ℕ} (S T : Boundary a) : Prop :=
  S.anchors = T.anchors ∧ ∀ p ∈ S.anchors, S.height p = T.height p

theorem Boundary.Agrees.prefix {a : ℕ} {S T : Boundary a} (h : S.Agrees T) (start : ℤ) :
    S.prefix start = T.prefix start := by
  unfold Boundary.prefix
  apply Finset.biUnion_congr h.1
  intro p hp
  simp only [h.2 p hp]

theorem Boundary.Agrees.tail {a : ℕ} {S T : Boundary a} (h : S.Agrees T) (start : ℤ) (H : ℕ) :
    S.tail start H = T.tail start H := by
  unfold Boundary.tail
  apply Finset.biUnion_congr h.1
  intro p hp
  simp only [h.2 p hp]

theorem Boundary.Agrees.fits {a H : ℕ} {S T : Boundary a} {base : Finset (Site 2)}
    (h : S.Agrees T) (hf : S.Fits base H) : T.Fits base H := by
  intro p hp
  have hp' : p ∈ S.anchors := h.1.symm ▸ hp
  rw [← h.2 p hp']
  exact hf p hp'

theorem Boundary.Agrees.phaseMatched {a : ℕ} {S T : Boundary a} (h : S.Agrees T) (M : ℕ) :
    PhaseMatched M S T := by
  refine ⟨h.1, fun p hp => ?_⟩
  rw [h.2 p hp]

theorem PhaseMatched.trans {a M : ℕ} {S T U : Boundary a}
    (h : PhaseMatched M S T) (k : PhaseMatched M T U) : PhaseMatched M S U :=
  ⟨h.1.trans k.1, fun p hp => (h.2 p hp).trans (k.2 p (h.1 ▸ hp))⟩

theorem indexed_erase_append_single_agrees {ι : Type*} [DecidableEq ι]
    {a : ℕ} (I : Finset ι) (i : ι) (hi : i ∈ I) (f g : ι ↪ Site 2) (h k : ι → ℕ)
    (hf : ((I.erase i : Finset ι) : Set ι).PairwiseDisjoint (fun j => (square a (f j)).finsetCells))
    (hg : (I : Set ι).PairwiseDisjoint (fun j => (square a (g j)).finsetCells))
    (he : ∀ j ∈ I.erase i, f j = g j ∧ h j = k j)
    (hcross : Disjoint (Boundary.ofIndexed a (I.erase i) f h hf).footprints
      (Boundary.single a (g i) (k i)).footprints) :
    ((Boundary.ofIndexed a (I.erase i) f h hf).append (Boundary.single a (g i) (k i)) hcross).Agrees
      (Boundary.ofIndexed a I g k hg) := by
  let S := Boundary.ofIndexed a (I.erase i) f h hf
  let T := S.append (Boundary.single a (g i) (k i)) hcross
  have hsupport : T.anchors = I.map g := by
    change (I.erase i).map f ∪ {g i} = I.map g
    ext p
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_map]
    constructor
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, (Finset.mem_erase.mp hj).2, (he j hj).1.symm⟩
      · exact ⟨i, hi, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hj' : j = i
      · subst j
        exact Or.inr rfl
      · have hmem := Finset.mem_erase.mpr ⟨hj', hj⟩
        exact Or.inl ⟨j, hmem, (he j hmem).1⟩
  refine ⟨hsupport, ?_⟩
  intro p hp
  have hp' : p ∈ I.map g := hsupport ▸ hp
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hp'
  rw [Boundary.ofIndexed_height]
  by_cases hj' : j = i
  · subst j
    have hi' : g i ∉ S.anchors := by
      intro hmem
      obtain ⟨j, hj, hjg⟩ := Finset.mem_map.mp hmem
      have hji := g.injective ((he j hj).1.symm.trans hjg)
      exact (Finset.mem_erase.mp hj).1 hji
    change (if g i ∈ S.anchors then S.height (g i) else k i) = k i
    rw [if_neg hi']
  · have hmem := Finset.mem_erase.mpr ⟨hj', hj⟩
    have hg' : g j ∈ S.anchors := Finset.mem_map.mpr ⟨j, hmem, (he j hmem).1⟩
    change (if g j ∈ S.anchors then S.height (g j) else k i) = k j
    rw [if_pos hg', ← (he j hmem).1, Boundary.ofIndexed_height]
    exact (he j hmem).2

end ContinuousRectangleTilings.ParticleBoundaryStages


