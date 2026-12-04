-- Prove2me | Definitions.hex_2f.hex_f6.Def_RectangleTilingsMultiDenseCarrierGeometry
-- name    : RectangleTilingsMultiDenseCarrierGeometry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:40:58.676775+00:00
-- url     : https://prove2.me/theorems/2ff64fd4-59fb-5a81-a33e-73f1e11a3853
-- title:
--   RectangleTilingsMultiDenseCarrierGeometry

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
import Definitions.hex_f3.hex_9a.Def_RectangleTilingsMultiDenseTransferChain
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_02.hex_e7.Def_RectangleTilingsParticleTransportPlan
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_35.hex_98.Def_RectangleTilingsDenseMacroBoundaries
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry

/-! The actual waiting obstacles for a finite dense-packet movie. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.MultiDenseTransferChain
open TypedParticle ParticleBoundaryStages ParticleRestGaps SparseDetours SparseDetourStages
open RealizedParticleReplacement MultiDenseContextMovies ParticleParking
open scoped Classical

abbrev WaitingIndex (N : ℕ) := Σ _ : Fin N, Option (Site 2)

def waitingTags {P : Finset (Box 3)} {M : ℕ+} {a N : ℕ} {work : Fin N → HalfOpenLatticeBox 2}
    (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells) (t j : Fin N) : Finset (Option (Site 2)) :=
  if j.val < t.val then (T j).sparse.anchors.image some else {none}

def waitingIndex {P : Finset (Box 3)} {M : ℕ+} {a N : ℕ} {work : Fin N → HalfOpenLatticeBox 2}
    (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells) (t : Fin N) : Finset (WaitingIndex N) :=
  (Finset.univ.erase t).sigma (waitingTags T t)

@[simp] theorem mem_waitingIndex_none {P : Finset (Box 3)} {M : ℕ+} {a N : ℕ}
    {work : Fin N → HalfOpenLatticeBox 2}
    (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells) (t j : Fin N) :
    ⟨j, none⟩ ∈ waitingIndex T t ↔ j ≠ t ∧ ¬j.val < t.val := by
  by_cases hlt : j.val < t.val <;> simp [waitingIndex, waitingTags, hlt]

@[simp] theorem mem_waitingIndex_some {P : Finset (Box 3)} {M : ℕ+} {a N : ℕ}
    {work : Fin N → HalfOpenLatticeBox 2}
    (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells) (t j : Fin N) (u : Site 2) :
    ⟨j, some u⟩ ∈ waitingIndex T t ↔ j ≠ t ∧ j.val < t.val ∧ u ∈ (T j).sparse.anchors := by
  by_cases hlt : j.val < t.val <;> simp [waitingIndex, waitingTags, hlt]

def waitingOrigin {N : ℕ} (origin : Fin N → Site 2) (x : WaitingIndex N) : Site 2 :=
  x.2.elim (origin x.1) id

def waitingSizes {N : ℕ} (sizes : Fin N → Box 2) (x : WaitingIndex N) : Box 2 :=
  x.2.elim (sizes x.1) (fun _ _ => 1)

def waitingOccupied {N : ℕ} (sizes : Fin N → Box 2) (occupied : ∀ j, Finset (Offset (sizes j)))
    (x : WaitingIndex N) : Finset (Offset (waitingSizes sizes x)) := by
  rcases x with ⟨j, tag⟩
  cases tag with
  | none => exact occupied j
  | some _ => exact Finset.univ

theorem unit_macro_box (p : Site 2) (a : ℕ) : macroGridBox p a (fun _ => 1) = square a p := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> simp [macroGridBox, runGeometryBox, square]

theorem unit_kept_cells (p : Site 2) (a : ℕ) (ha : 0 < a) :
    (Finset.univ : Finset (Offset (fun _ : Fin 2 => (1 : ℕ+)))).biUnion
      (fun o => (macroCellBox p a o).finsetCells) = (square a p).finsetCells := by
  have hA := (macroSubset_univ_agrees_macro p a ha (fun _ => 1) 0).1
  have hf : (Boundary.macroSubset p a ha (fun _ => 1) Finset.univ (fun _ => 0)).footprints =
      (Boundary.ofMacroGrid p a ha (fun _ => 1) 0).footprints := by
    unfold Boundary.footprints
    rw [hA]
  rw [Boundary.macroSubset_footprints, Boundary.macro_footprints, unit_macro_box] at hf
  exact hf

/-- Earlier sparse particles are literal singleton occupied macro packets;
later dense arrays remain single whole-carrier obstacles. -/
theorem waiting_footprints {P : Finset (Box 3)} {M : ℕ+} {a N : ℕ}
    {work : Fin N → HalfOpenLatticeBox 2}
    (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells)
    (origin : Fin N → Site 2) (sizes : Fin N → Box 2) (occupied : ∀ j, Finset (Offset (sizes j)))
    (ha : 0 < a)
    (hdense : ∀ j, (T j).dense.footprints = (occupied j).biUnion (fun o => (macroCellBox (origin j) a o).finsetCells))
    (t : Fin N) :
    (Finset.univ.erase t).biUnion (fun j => (stagePacket T t.val j).footprints) =
      (waitingIndex T t).biUnion (fun x => (waitingOccupied sizes occupied x).biUnion
        (fun o => (macroCellBox (waitingOrigin origin x) a o).finsetCells)) := by
  ext u
  constructor
  · intro hu
    obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp hu
    have hjt : j ≠ t := (Finset.mem_erase.mp hj).1
    by_cases hlt : j.val < t.val
    · simp only [stagePacket, if_pos hlt] at hu
      obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.mp hu
      refine Finset.mem_biUnion.mpr ⟨⟨j, some v⟩, (mem_waitingIndex_some T t j v).mpr ⟨hjt, hlt, hv⟩, ?_⟩
      change u ∈ (Finset.univ : Finset (Offset (fun _ : Fin 2 => (1 : ℕ+)))).biUnion
        (fun o => (macroCellBox v a o).finsetCells)
      rw [unit_kept_cells v a ha]
      exact hu
    · simp only [stagePacket, if_neg hlt, hdense] at hu
      refine Finset.mem_biUnion.mpr ⟨⟨j, none⟩, (mem_waitingIndex_none T t j).mpr ⟨hjt, hlt⟩, ?_⟩
      exact hu
  · intro hu
    obtain ⟨⟨j, tag⟩, hj, hu⟩ := Finset.mem_biUnion.mp hu
    cases tag with
    | none =>
      obtain ⟨hjt, hlt⟩ := (mem_waitingIndex_none T t j).mp hj
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hjt, Finset.mem_univ _⟩, ?_⟩
      simpa only [stagePacket, if_neg hlt, hdense] using hu
    | some v =>
      obtain ⟨hjt, hlt, hv⟩ := (mem_waitingIndex_some T t j v).mp hj
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hjt, Finset.mem_univ _⟩, ?_⟩
      change u ∈ (Finset.univ : Finset (Offset (fun _ : Fin 2 => (1 : ℕ+)))).biUnion
        (fun o => (macroCellBox v a o).finsetCells) at hu
      rw [unit_kept_cells v a ha] at hu
      simpa only [stagePacket, if_pos hlt] using (Finset.mem_biUnion.mpr ⟨v, hv, hu⟩ : u ∈ (T j).sparse.footprints)

theorem waitingIndex_card_le {P : Finset (Box 3)} {M : ℕ+} {a N : ℕ}
    {work : Fin N → HalfOpenLatticeBox 2}
    (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells) (t : Fin N) (B : ℕ)
    (hb : ∀ j, (T j).sparse.anchors.card ≤ B) : (waitingIndex T t).card ≤ N * (B + 1) := by
  rw [waitingIndex, Finset.card_sigma]
  calc
    ∑ j ∈ Finset.univ.erase t, (waitingTags T t j).card ≤ ∑ _j ∈ Finset.univ.erase t, (B + 1) := by
      apply Finset.sum_le_sum
      intro j _
      unfold waitingTags
      split
      · exact Finset.card_image_le.trans ((hb j).trans (Nat.le_succ B))
      · simp
    _ = (Finset.univ.erase t).card * (B + 1) := by simp
    _ ≤ N * (B + 1) := Nat.mul_le_mul_right _ (by simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := t))

theorem separated_subboxes {A B W V : HalfOpenLatticeBox 2} {g : ℤ}
    (h : W.SeparatedBy V g) (hA : A.IsNestedIn W) (hB : B.IsNestedIn V) : A.SeparatedBy B g :=
  ParticleTransportPlan.separated_symm ((ParticleTransportPlan.separated_symm (h.subbox_left hA)).subbox_left hB)







/-- Reversing the owner order converts the waiting state of a gathering
movie to the same dense-versus-singleton carrier decomposition. -/
theorem gather_waiting_reindex {P : Finset (Box 3)} {M : ℕ+} {a N : ℕ}
    {work : Fin N → HalfOpenLatticeBox 2}
    (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells) (t : Fin N) :
    (Finset.univ.erase t).biUnion (fun j => (stagePacket (fun j => reverseTransfer (T j)) t.val j).footprints) =
      (Finset.univ.erase t.rev).biUnion
        (fun j => (stagePacket (fun j => T j.rev) t.rev.val j).footprints) := by
  ext u
  constructor
  · intro hu
    obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp hu
    have hne : j ≠ t := (Finset.mem_erase.mp hj).1
    have hneVal : j.val ≠ t.val := fun he => hne (Fin.ext he)
    have hlt : j.rev.val < t.rev.val ↔ ¬j.val < t.val := by
      have hjr : j.rev.val = N - (j.val + 1) := rfl
      have htr : t.rev.val = N - (t.val + 1) := rfl
      have := j.isLt; have := t.isLt; omega
    have hd : (T j.rev.rev).dense = (T j).dense := congrArg (fun k : Fin N => (T k).dense) (Fin.rev_rev j)
    have hs : (T j.rev.rev).sparse = (T j).sparse := congrArg (fun k : Fin N => (T k).sparse) (Fin.rev_rev j)
    refine Finset.mem_biUnion.mpr ⟨j.rev, Finset.mem_erase.mpr
      ⟨fun he => hne (by simpa using congrArg Fin.rev he), Finset.mem_univ _⟩, ?_⟩
    by_cases hjt : j.val < t.val
    · have hrev : ¬j.rev.val < t.rev.val := by omega
      simpa only [stagePacket, if_pos hjt, if_neg hrev, reverseTransfer, hd] using hu
    · have hrev : j.rev.val < t.rev.val := hlt.mpr hjt
      simpa only [stagePacket, if_neg hjt, if_pos hrev, reverseTransfer, hs] using hu
  · intro hu
    obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp hu
    have hne : j ≠ t.rev := (Finset.mem_erase.mp hj).1
    have hneVal : j.rev.val ≠ t.val := fun he => hne (by simpa using congrArg Fin.rev (Fin.ext he))
    have hlt : j.val < t.rev.val ↔ ¬j.rev.val < t.val := by
      have hjr : j.rev.val = N - (j.val + 1) := rfl
      have htr : t.rev.val = N - (t.val + 1) := rfl
      have := j.isLt; have := t.isLt; omega
    refine Finset.mem_biUnion.mpr ⟨j.rev, Finset.mem_erase.mpr
      ⟨fun he => hne (by simpa using congrArg Fin.rev he), Finset.mem_univ _⟩, ?_⟩
    by_cases hjt : j.rev.val < t.val
    · have hrev : ¬j.val < t.rev.val := by omega
      simpa only [stagePacket, if_pos hjt, if_neg hrev, reverseTransfer] using hu
    · have hrev : j.val < t.rev.val := hlt.mpr hjt
      simpa only [stagePacket, if_neg hjt, if_pos hrev, reverseTransfer] using hu



end ContinuousRectangleTilings.MultiDenseTransferChain


