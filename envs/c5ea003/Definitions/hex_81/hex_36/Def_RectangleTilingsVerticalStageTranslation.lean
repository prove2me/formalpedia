-- Prove2me | Definitions.hex_81.hex_36.Def_RectangleTilingsVerticalStageTranslation
-- name    : RectangleTilingsVerticalStageTranslation
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:31:59.329514+00:00
-- url     : https://prove2.me/theorems/81362e72-2c4e-595e-ae42-c19f1dcdad2f
-- title:
--   RectangleTilingsVerticalStageTranslation

import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Associated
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
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling

/-! Changing a positive stage's literal start preserves its type boundary. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem tailPrismCells_rebase {n : ℕ} (start shift : ℤ) (H : ℕ) (U : Finset (Site n)) :
    tailPrismCells (start + shift) H U =
      (tailPrismCells start H U).image (fun p => (Pi.single 0 shift : Site (n + 1)) + p) := by
  classical
  let g : Site (n + 1) := Pi.single 0 shift
  change tailPrismCells (start + shift) H U = (tailPrismCells start H U).image (fun p => g + p)
  have hg0 : g 0 = shift := by simp [g]
  have hg (j : Fin n) : g j.succ = 0 := Pi.single_eq_of_ne j.succ_ne_zero shift
  ext u
  constructor
  · intro hu
    have huv := (mem_tailPrismCells _ _ _ _).mp hu
    refine Finset.mem_image.mpr ⟨u - g, (mem_tailPrismCells _ _ _ _).mpr ?_, by abel⟩
    simp only [Pi.sub_apply, hg0, hg, sub_zero]
    exact ⟨by omega, by omega, huv.2.2⟩
  · intro hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    have h := (mem_tailPrismCells _ _ _ _).mp hp
    apply (mem_tailPrismCells _ _ _ _).mpr
    simp only [Pi.add_apply, hg0, hg, zero_add]
    exact ⟨by omega, by omega, h.2.2⟩

namespace ParticleBoundaryStages

theorem Boundary.prefix_rebase {a : ℕ} (A : Boundary a) (start shift : ℤ) :
    A.prefix (start + shift) =
      (A.prefix start).image (fun p => (Pi.single 0 shift : Site 3) + p) := by
  classical
  simp only [Boundary.prefix, Finset.biUnion_image, tailPrismCells_rebase]

theorem Boundary.tail_rebase {a : ℕ} (A : Boundary a) (start shift : ℤ) (H : ℕ) :
    A.tail (start + shift) H =
      (A.tail start H).image (fun p => (Pi.single 0 shift : Site 3) + p) := by
  classical
  simp only [Boundary.tail, Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro p _
  have he : start + shift + (A.height p : ℤ) = (start + (A.height p : ℤ)) + shift := by ring
  rw [he, tailPrismCells_rebase]

/-- Translate a literal certified stage in the height direction,
including the same translation of every protected physical cell. -/
theorem PositiveBoundaryStage.rebase {a H : ℕ} {P : Finset (Box 3)} {base : Finset (Site 2)}
    {S T : Boundary a} {extra : Finset (Site 3)} {start : ℤ}
    (h : PositiveBoundaryStage P base S T extra start H) (shift : ℤ) :
    PositiveBoundaryStage P base S T (extra.image (fun p => (Pi.single 0 shift : Site 3) + p))
      (start + shift) H := by
  let g : Site 3 := Pi.single 0 shift
  have hinj : Function.Injective (fun p : Site 3 => g + p) := fun p q he => add_left_cancel he
  refine ⟨h.inputFits, h.outputFits, ?_, ?_, ?_, ?_⟩
  · rw [tailPrismCells_rebase]
    exact Finset.image_subset_image h.extraSubset
  · rw [Boundary.prefix_rebase, Boundary.tail_rebase]
    exact (Finset.disjoint_image hinj).mpr h.reservesDisjoint
  · rw [Boundary.prefix_rebase, Boundary.tail_rebase, ← Finset.image_union]
    exact (Finset.disjoint_image hinj).mpr h.extrasDisjoint
  · unfold stageRegion
    rw [tailPrismCells_rebase, Boundary.prefix_rebase, Boundary.tail_rebase,
      ← Finset.image_union, ← Finset.image_union, ← Finset.image_sdiff _ _ hinj]
    exact h.tile.translate_image g

end ParticleBoundaryStages
end ContinuousRectangleTilings


