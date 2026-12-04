-- Prove2me | Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
-- name    : RectangleTilingsParticleMacroGrid
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:58:03.815202+00:00
-- url     : https://prove2.me/theorems/b6322ceb-1bda-58e2-8875-f9bfadc12437
-- title:
--   RectangleTilingsParticleMacroGrid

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
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_a2.hex_b0.Def_RectangleTilingsParticleStages
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_27.hex_35.Def_RectangleTilingsPlacedParticleCharge
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_98.hex_66.Def_RectangleTilingsParticleUpdates
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry

/-!
# Literal macro-particle grids

A macro-packet is the actual disjoint grid of square footprints. Its
physical spacing preserves the phase inventory when the square side is
one modulo the common period.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle

def macroGridBox (p : Site 2) (a : ℕ) (sizes : Box 2) : HalfOpenLatticeBox 2 :=
  runGeometryBox p fun i => a * (sizes i : ℕ)

def macroCellAnchor {sizes : Box 2} (p : Site 2) (a : ℕ) (o : Offset sizes) : Site 2 :=
  fun i => p i + ((a * (o i).val : ℕ) : ℤ)

def macroCellBox {sizes : Box 2} (p : Site 2) (a : ℕ) (o : Offset sizes) : HalfOpenLatticeBox 2 :=
  runGeometryBox (macroCellAnchor p a o) fun _ => a

private theorem macroGrid_width (p : Site 2) (a : ℕ) (sizes : Box 2) (i : Fin 2) :
    regularBoxWidth (macroGridBox p a sizes) i = a * (sizes i : ℕ) := by
  simp only [regularBoxWidth, macroGridBox, runGeometryBox, add_sub_cancel_left, Int.toNat_natCast]

theorem macroGrid_thick (p : Site 2) (a : ℕ) (sizes : Box 2) (i : Fin 2) :
    (a : ℤ) ≤ (macroGridBox p a sizes).upper i - (macroGridBox p a sizes).lower i := by
  have hle : a ≤ a * (sizes i : ℕ) := by
    calc
      a = a * 1 := (Nat.mul_one a).symm
      _ ≤ a * (sizes i : ℕ) := Nat.mul_le_mul_left a (sizes i).pos
  simpa [macroGridBox, runGeometryBox] using (Int.ofNat_le.mpr hle)

private theorem regularIntervalCut_exact_mul (start : ℤ) (a n k : ℕ)
    (ha : 0 < a) (hk : k ≤ n) :
    regularIntervalCut start (a * n) a k = start + ((a * k : ℕ) : ℤ) := by
  have hdiv : a * n / a = n := Nat.mul_div_cancel_left n ha
  unfold regularIntervalCut
  rw [hdiv]
  split
  · push_cast
    ring
  · have he : k = n := by omega
    rw [he]

/-- Grid indices are indexed by the recorded number of particles on each axis. -/
def macroCellIndex (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2) :
    Offset sizes ≃ RegularBoxCellIndex (macroGridBox p a sizes) a :=
  Equiv.piCongrRight fun i => finCongr
    (by rw [macroGrid_width p a sizes i, Nat.mul_div_cancel_left _ ha])

@[simp] theorem macroCellIndex_val (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (o : Offset sizes) (i : Fin 2) : ((macroCellIndex p a ha sizes o) i).val = (o i).val := by
  simp [macroCellIndex]

theorem macroCellBox_eq_regularCell (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (o : Offset sizes) :
    macroCellBox p a o =
      regularBoxCell (macroGridBox p a sizes) a (macroCellIndex p a ha sizes o) := by
  apply HalfOpenLatticeBox.ext <;> funext i
  · change p i + ((a * (o i).val : ℕ) : ℤ) =
      regularIntervalCut (p i) (regularBoxWidth (macroGridBox p a sizes) i) a
        ((macroCellIndex p a ha sizes o) i).val
    rw [macroCellIndex_val, macroGrid_width, regularIntervalCut_exact_mul _ _ _ _ ha (o i).isLt.le]
  · change p i + ((a * (o i).val : ℕ) : ℤ) + (a : ℤ) =
      regularIntervalCut (p i) (regularBoxWidth (macroGridBox p a sizes) i) a
        (((macroCellIndex p a ha sizes o) i).val + 1)
    rw [macroCellIndex_val, macroGrid_width, regularIntervalCut_exact_mul _ _ _ _ ha (o i).isLt]
    push_cast
    ring

theorem macroGridCells_pairwiseDisjoint (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2) :
    (Set.univ : Set (Offset sizes)).PairwiseDisjoint (fun o => (macroCellBox p a o).finsetCells) := by
  intro o _ t _ hne
  simp_rw [macroCellBox_eq_regularCell p a ha sizes]
  exact regularBoxCells_pairwiseDisjoint _ _ ha (macroGrid_thick p a sizes) trivial trivial
    (fun he => hne ((macroCellIndex p a ha sizes).injective he))

theorem macroGridCells_cover (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2) :
    (Finset.univ : Finset (Offset sizes)).biUnion (fun o => (macroCellBox p a o).finsetCells) =
      (macroGridBox p a sizes).finsetCells := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨o, _, ho⟩ := Finset.mem_biUnion.mp hu
    rw [macroCellBox_eq_regularCell p a ha sizes] at ho
    exact regularBoxCell_subset _ _ ha (macroGrid_thick p a sizes) _ ho
  · intro hu
    obtain ⟨k, hk, _⟩ := existsUnique_regularBoxCell _ _ ha (macroGrid_thick p a sizes) u hu
    obtain ⟨o, rfl⟩ := (macroCellIndex p a ha sizes).surjective k
    rw [← macroCellBox_eq_regularCell p a ha sizes] at hk
    exact Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ _, hk⟩

theorem macroCell_kind_eq_unitPhase (M : ℕ+) (a : ℕ) (ha : Nat.ModEq (M : ℕ) a 1)
    {sizes : Box 2} (p : Site 2) (o : Offset sizes) (h : ℕ) (z : ℤ)
    (hz : (h : ℤ) ≡ z [ZMOD (M : ℕ)]) :
    (PlacedParticle.mk (macroCellAnchor p a o) h).kind M =
      atom M (anchorAtHeight (p + offsetVector o) z) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact phase_congr M hz
  · have hphase := Int.natCast_modEq_iff.mpr (ParticleUpdates.baseline_side_phase M a (o j).val ha)
    exact phase_congr M ((Int.ModEq.refl (p j)).add hphase)

theorem placedInventory_eq_sum {ι : Type*} (M : ℕ+) (T : Finset ι) (placed : ι → PlacedParticle) :
    placedInventory M T placed = ∑ i ∈ T, ({(placed i).kind M} : Inventory M) := by
  classical
  induction T using Finset.induction_on with
  | empty => rfl
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi, ← ih]
    unfold placedInventory
    rw [Finset.insert_val_of_notMem hi, Multiset.map_cons, Multiset.singleton_add]

/-- An actual macro-packet at its literal common height has the canonical
inventory used by the tile replacement rule. -/
theorem placed_updatePacket_inventory (M : ℕ+) (R : Box 3) (p : Site 2) (a h : ℕ)
    (ha : Nat.ModEq (M : ℕ) a 1) (z : ℤ) (hz : (h : ℤ) ≡ z [ZMOD (M : ℕ)]) :
    placedInventory M (Finset.univ : Finset (Offset (tailBox R)))
      (fun o => ⟨macroCellAnchor p a o, h⟩) = tilePacket M R p z := by
  rw [placedInventory_eq_sum]
  unfold tilePacket
  apply Finset.sum_congr rfl
  intro o _
  rw [macroCell_kind_eq_unitPhase M a ha p o h z hz]
  rfl



end ContinuousRectangleTilings.TypedParticle


