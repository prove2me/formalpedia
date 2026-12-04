-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.exists_outsideArrayTrackPlacement_with_fixed_ends
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:03:54.625425+00:00
-- url     : https://prove2.me/submissions/a1891854-63a6-4bd9-ba37-5ab1097ae542

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_e8.hex_a0.Def_RectangleTilingsArrayGridPlacement
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_a5.hex_35.Def_RectangleTilingsParallelArrayTracks
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_f0.hex_52.Def_RectangleTilingsParallelArrayUpdates
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_54.hex_d6.Def_RectangleTilingsFaceChargeGenerators
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Theorems.hex_74.hex_55.Thm_ContinuousRectangleTilings_ProjectedArray_exists_arrayGridPlacement

/-! The parallel array word uses one index per persistent physical track. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}





namespace ArrayTrack











theorem after_tile_anchor (i : Fin 4) (t : ArrayTrack P) :
    (t.after i).tile = t.source.tile ∧ (t.after i).anchor = t.source.anchor := by
  by_cases h : t.kind = .update <;> simp [after, h, heightUpdate]











end ArrayTrack
end ContinuousRectangleTilings.ProjectedArray

end

/-! Periodic array strips exactly cover a rectangular machine room. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

theorem arrayGridStrip_lower (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width s : ℕ) :
    (arrayGridStrip B axis width s).lower axis = B.lower axis + (s : ℤ) * (width : ℤ) := by
  simp [arrayGridStrip, HalfOpenLatticeBox.axisSlab]

theorem arrayGridStrip_upper (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width s : ℕ) :
    (arrayGridStrip B axis width s).upper axis = B.lower axis + ((s : ℤ) + 1) * (width : ℤ) := by
  simp [arrayGridStrip, HalfOpenLatticeBox.axisSlab]









end ContinuousRectangleTilings.ProjectedArray

end

/-! Retain the exact event and cap anchors while placing internal tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

theorem ArrayTrack.birthRow_eq_zero_iff (M : ℕ+) (p : ArrayTrack P) :
    p.birthRow M = 0 ↔ p.kind = .input := by
  by_cases h : p.kind = .input <;> simp [birthRow, h]

theorem ArrayTrack.deathColumn_eq_zero_iff (M : ℕ+) (i : Fin 4) (p : ArrayTrack P) :
    p.deathColumn M i = 0 ↔ p.kind = .output := by
  by_cases h : p.kind = .output <;> simp [deathColumn, h]

/-- Footprints inside different grid strips have at least the requested
separation, even when the strips share a face. -/
theorem arrayGridStrip_separated_inside (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width s t gap : ℕ)
    (hne : s ≠ t) (A C : HalfOpenLatticeBox 3)
    (hA : (arrayGridStrip B axis width s).lower axis + (gap : ℤ) ≤ A.lower axis ∧
      A.upper axis + (gap : ℤ) ≤ (arrayGridStrip B axis width s).upper axis)
    (hC : (arrayGridStrip B axis width t).lower axis + (gap : ℤ) ≤ C.lower axis ∧
      C.upper axis + (gap : ℤ) ≤ (arrayGridStrip B axis width t).upper axis) :
    A.SeparatedBy C (gap : ℤ) := by
  have hs (p q : ℕ) (h : p < q) :
      (arrayGridStrip B axis width p).upper axis ≤ (arrayGridStrip B axis width q).lower axis := by
    rw [arrayGridStrip_upper, arrayGridStrip_lower]
    have hn : (p : ℤ) + 1 ≤ (q : ℤ) := by omega
    have hm := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg width)
    omega
  have hG := Int.natCast_nonneg gap
  rcases lt_or_gt_of_ne hne with h | h
  · have hz := hs s t h
    exact ⟨axis, Or.inl (by omega)⟩
  · have hz := hs t s h
    exact ⟨axis, Or.inr (by omega)⟩

/-- The terminal rows and columns keep their actual preassigned anchors.
Interior tracks may move by periods into their free grid cells. -/
theorem exists_arrayTrackPlacement_with_fixed_ends (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (n scale g width : ℕ) (ha : Nat.ModEq (M : ℕ) scale 1)
    (B : HalfOpenLatticeBox 3) (t : Fin n → ArrayTrack P)
    (hWide : footprintPackingWidth (M : ℕ) scale g n ≤ width)
    (hDepth : (footprintPackingWidth (M : ℕ) scale g n : ℤ) ≤ B.upper 2 - B.lower 2)
    (hRows : (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ) ≤ B.upper 0 - B.lower 0)
    (hCols : (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ) ≤ B.upper 1 - B.lower 1) :
    let fixed := fun j => (t j).kind = .input ∨ (t j).kind = .output
    let row := fun j => arrayGridStrip B 0 width ((t j).birthRow M).val
    let col := fun j => arrayGridStrip B 1 width ((t j).deathColumn M i).val
    let fits := fun j (a : Atom P) => ∀ k G, (G = row j ∨ G = col j) →
      (G : HalfOpenLatticeBox 3).lower k + (g : ℤ) ≤ (arrayFootprint i a scale).lower k ∧
        (arrayFootprint i a scale).upper k + (g : ℤ) ≤ G.upper k
    (∀ j, fixed j → fits j (t j).source) →
    (∀ j k, j ≠ k → fixed j → fixed k →
      (arrayFootprint i (t j).source scale).SeparatedBy (arrayFootprint i (t k).source scale) (g : ℤ)) →
    ∃ placed : Fin n → Atom P,
      (∀ j, fixed j → placed j = (t j).source) ∧
      (∀ j, (placed j).tile = (t j).source.tile ∧ (placed j).height = (t j).source.height ∧
        ∀ k, (placed j).anchor k ≡ (t j).source.anchor k [ZMOD (M : ℤ)]) ∧
      (∀ j, fits j (placed j)) ∧
      Pairwise (fun j k => (arrayFootprint i (placed j) scale).SeparatedBy
        (arrayFootprint i (placed k) scale) (g : ℤ)) := by
  classical
  intro fixed row col fits hFixed hFixedSep
  obtain ⟨free, hFree, hFitFree, hSepFree⟩ := exists_arrayGridPlacement M i hM n scale g _ _ width ha
    B (fun j => (t j).source) (fun j => (t j).birthRow M) (fun j => (t j).deathColumn M i)
    hWide hDepth hRows hCols
  let placed (j : Fin n) := if fixed j then (t j).source else free j
  have hfit (j : Fin n) : fits j (placed j) := by
    by_cases h : fixed j
    · simpa [placed, h] using hFixed j h
    · simpa only [placed, if_neg h] using hFitFree j
  have mixed (j k : Fin n) (hj : fixed j) (hk : ¬fixed k) :
      (arrayFootprint i (placed j) scale).SeparatedBy (arrayFootprint i (placed k) scale) (g : ℤ) := by
    rcases hj with hJ | hJ
    · have hNe : ((t j).birthRow M).val ≠ ((t k).birthRow M).val := by
        intro he
        have hj0 := ((t j).birthRow_eq_zero_iff M).mpr hJ
        have hk0 := (Fin.ext he).symm.trans hj0
        exact hk (Or.inl (((t k).birthRow_eq_zero_iff M).mp hk0))
      exact arrayGridStrip_separated_inside B 0 width _ _ g hNe _ _
        (hfit j 0 (row j) (Or.inl rfl)) (hfit k 0 (row k) (Or.inl rfl))
    · have hNe : ((t j).deathColumn M i).val ≠ ((t k).deathColumn M i).val := by
        intro he
        have hj0 := ((t j).deathColumn_eq_zero_iff M i).mpr hJ
        have hk0 := (Fin.ext he).symm.trans hj0
        exact hk (Or.inr (((t k).deathColumn_eq_zero_iff M i).mp hk0))
      exact arrayGridStrip_separated_inside B 1 width _ _ g hNe _ _
        (hfit j 1 (col j) (Or.inr rfl)) (hfit k 1 (col k) (Or.inr rfl))
  refine ⟨placed, fun j hj => if_pos hj, ?_, hfit, ?_⟩
  · intro j
    by_cases h : fixed j
    · simp [placed, h, Int.ModEq.refl]
    · simpa [placed, h] using hFree j
  · intro j k hne
    by_cases hj : fixed j <;> by_cases hk : fixed k
    · simpa [placed, hj, hk] using hFixedSep j k hne hj hk
    · exact mixed j k hj hk
    · obtain ⟨axis, h⟩ := mixed k j hk hj
      exact ⟨axis, h.symm⟩
    · simpa [placed, hj, hk] using hSepFree hne

end ContinuousRectangleTilings.ProjectedArray

end

/-! Fixed outside carriers and their exact residue inventories. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)}



namespace ArrayBoundary

variable {movie : Fin 4} {scale : ℕ}



theorem residueInventory_carriers (M : ℕ+) (A : ArrayBoundary P movie scale) :
    (A.residueInventory M).map Atom.carrier = A.carriers.val := by
  simp only [residueInventory, Multiset.map_map]
  change A.carriers.val.map (fun p => p) = A.carriers.val
  exact Multiset.map_id _

theorem mem_residueInventory (M : ℕ+) (A : ArrayBoundary P movie scale) (a : Atom P) :
    a ∈ A.residueInventory M ↔ a.carrier ∈ A.carriers ∧ a = (A.atom a.carrier).heightResidue M := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp h
    exact ⟨hp, rfl⟩
  · rintro ⟨hp, he⟩
    exact Multiset.mem_map.mpr ⟨a.carrier, hp, he.symm⟩

theorem carriers_of_keyInventory {ι : Type*} (A : ArrayBoundary P movie scale)
    (I : Finset ι) (key : ι → ArrayCarrier P) (hVal : I.val.map key = A.carriers.val) :
    I.image key = A.carriers ∧ Set.InjOn key (I : Set ι) := by
  have hN : (I.val.map key).Nodup := by rw [hVal]; exact A.carriers.nodup
  refine ⟨?_, fun p hp q hq he => Multiset.inj_on_of_nodup_map hN p hp q hq he⟩
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have h : key q ∈ I.val.map key := Multiset.mem_map.mpr ⟨q, hq, rfl⟩
    rwa [hVal] at h
  · intro hp
    have h : p ∈ I.val.map key := by rw [hVal]; exact hp
    obtain ⟨q, hq, he⟩ := Multiset.mem_map.mp h
    exact Finset.mem_image.mpr ⟨q, hq, he⟩





end ArrayBoundary

namespace ArrayTrack





theorem indexed_inputInventory {ι : Type*} (I : Finset ι) (t : ι → ArrayTrack P) :
    inputInventory (I.val.map t) = (I.filter fun p => (t p).kind = .input).val.map (fun p => (t p).source) := by
  simp only [inputInventory, Multiset.filter_map, Multiset.map_map, Function.comp_def, Finset.filter_val]

theorem indexed_outputInventory {ι : Type*} (M : ℕ+) (movie : Fin 4)
    (I : Finset ι) (t : ι → ArrayTrack P) :
    outputInventory (I.val.map t) M movie = (I.filter fun p => (t p).kind = .output).val.map
      (fun p => ((t p).after movie).heightResidue M) := by
  simp only [outputInventory, Multiset.filter_map, Multiset.map_map, Function.comp_def, Finset.filter_val]

theorem input_source_readback {ι : Type*} {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (A : ArrayBoundary P movie scale) (I : Finset ι) (t : ι → ArrayTrack P)
    (hRead : inputInventory (I.val.map t) = A.residueInventory M)
    (p : ι) (hp : p ∈ I) (hKind : (t p).kind = .input) :
    (t p).source.carrier ∈ A.carriers ∧
      (t p).source = (A.atom (t p).source.carrier).heightResidue M := by
  apply (A.mem_residueInventory M _).mp
  rw [← hRead, indexed_inputInventory]
  exact Multiset.mem_map.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hKind⟩, rfl⟩

theorem output_source_readback {ι : Type*} {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (A : ArrayBoundary P movie scale) (I : Finset ι) (t : ι → ArrayTrack P)
    (hRead : outputInventory (I.val.map t) M movie = A.residueInventory M)
    (p : ι) (hp : p ∈ I) (hKind : (t p).kind = .output) (hHeight : (t p).source.height < (M : ℕ)) :
    (t p).source.carrier ∈ A.carriers ∧
      (t p).source = (A.atom (t p).source.carrier).heightResidue M := by
  apply (A.mem_residueInventory M _).mp
  rw [← hRead, indexed_outputInventory]
  refine Multiset.mem_map.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hKind⟩, ?_⟩
  simp only [after, hKind, reduceCtorEq, if_false]
  apply Atom.ext
  · rfl
  · rfl
  · exact Nat.mod_eq_of_lt hHeight

theorem input_carriers_val {ι : Type*} {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (A : ArrayBoundary P movie scale) (I : Finset ι) (t : ι → ArrayTrack P)
    (hRead : inputInventory (I.val.map t) = A.residueInventory M) :
    (I.filter fun p => (t p).kind = .input).val.map (fun p => (t p).source.carrier) = A.carriers.val := by
  have h := congrArg (Multiset.map Atom.carrier) hRead
  rw [indexed_inputInventory, A.residueInventory_carriers M, Multiset.map_map] at h
  exact h

theorem output_carriers_val {ι : Type*} {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (A : ArrayBoundary P movie scale) (I : Finset ι) (t : ι → ArrayTrack P)
    (hRead : outputInventory (I.val.map t) M movie = A.residueInventory M) :
    (I.filter fun p => (t p).kind = .output).val.map (fun p => (t p).source.carrier) = A.carriers.val := by
  have h := congrArg (Multiset.map Atom.carrier) hRead
  rw [indexed_outputInventory, A.residueInventory_carriers M, Multiset.map_map] at h
  have he (p : ι) : (((t p).after movie).heightResidue M).carrier = (t p).source.carrier := by
    exact Prod.ext ((t p).after_tile_anchor movie).1 ((t p).after_tile_anchor movie).2
  simpa only [Function.comp_apply, he] using h

theorem input_roomFits {ι : Type*} {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (A : ArrayBoundary P movie scale) (I : Finset ι) (t : ι → ArrayTrack P)
    (hRead : inputInventory (I.val.map t) = A.residueInventory M)
    (room : HalfOpenLatticeBox 3) (width gap : ℕ) (hSlots : A.InputRoomSlots M room width gap)
    (p : ι) (hp : p ∈ I) (hKind : (t p).kind = .input) :
    RoomFits M movie scale room width gap (t p) (t p).source := by
  obtain ⟨q, hq, hS⟩ : ∃ q ∈ A.carriers, (t p).source = (A.atom q).heightResidue M := by
    have h := input_source_readback M A I t hRead p hp hKind
    exact ⟨_, h.1, h.2⟩
  intro k G hG
  have hF : arrayFootprint movie (t p).source scale = arrayFootprint movie (A.atom q) scale := by
    rw [hS]
    rfl
  rw [hF]
  apply hSlots q hq k G
  rcases hG with hG | hG
  · left
    simpa only [birthRow, hKind, if_pos, Fin.val_zero] using hG
  · right
    simpa [deathColumn, after, hKind, hS, Atom.heightResidue, ArrayBoundary.atom, Nat.mod_mod] using hG

theorem output_roomFits {ι : Type*} {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (A : ArrayBoundary P movie scale) (I : Finset ι) (t : ι → ArrayTrack P)
    (hRead : outputInventory (I.val.map t) M movie = A.residueInventory M)
    (room : HalfOpenLatticeBox 3) (width gap : ℕ) (hSlots : A.OutputRoomSlots M room width gap)
    (p : ι) (hp : p ∈ I) (hKind : (t p).kind = .output) (hHeight : (t p).source.height < (M : ℕ)) :
    RoomFits M movie scale room width gap (t p) (t p).source := by
  obtain ⟨q, hq, hS⟩ : ∃ q ∈ A.carriers, (t p).source = (A.atom q).heightResidue M := by
    have h := output_source_readback M A I t hRead p hp hKind hHeight
    exact ⟨_, h.1, h.2⟩
  intro k G hG
  have hF : arrayFootprint movie (t p).source scale = arrayFootprint movie (A.atom q) scale := by
    rw [hS]
    rfl
  rw [hF]
  apply hSlots q hq k G
  rcases hG with hG | hG
  · left
    simpa [birthRow, hKind, hS, Atom.heightResidue, ArrayBoundary.atom, Nat.mod_mod] using hG
  · right
    simpa only [deathColumn, hKind, if_pos, Fin.val_zero] using hG

end ArrayTrack

/-- The endpoint slots separate input and output families from each
other. Within each family the actual outside separation and exact
inventory multiplicity rule out duplicate fixed carriers. -/
theorem exists_outsideArrayTrackPlacement_with_fixed_ends_p2mProof_57c1dfd1c873 {movie : Fin 4} {scale : ℕ}
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (n gap width : ℕ) (ha : Nat.ModEq (M : ℕ) scale 1)
    (room : HalfOpenLatticeBox 3) (t : Fin n → ArrayTrack P)
    (A B : ArrayBoundary P movie scale)
    (hInput : ArrayTrack.inputInventory ((Finset.univ : Finset (Fin n)).val.map t) = A.residueInventory M)
    (hOutput : ArrayTrack.outputInventory ((Finset.univ : Finset (Fin n)).val.map t) M movie = B.residueInventory M)
    (hHeight : ∀ j, (t j).source.height < (M : ℕ))
    (hInputSlots : A.InputRoomSlots M room width gap) (hOutputSlots : B.OutputRoomSlots M room width gap)
    (hInputSep : (A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (A.atom p) scale).SeparatedBy (arrayFootprint movie (A.atom q) scale) (gap : ℤ))
    (hOutputSep : (B.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (B.atom p) scale).SeparatedBy (arrayFootprint movie (B.atom q) scale) (gap : ℤ))
    (hWide : footprintPackingWidth (M : ℕ) scale gap n ≤ width)
    (hDepth : (footprintPackingWidth (M : ℕ) scale gap n : ℤ) ≤ room.upper 2 - room.lower 2)
    (hRows : (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ) ≤ room.upper 0 - room.lower 0)
    (hCols : (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ) ≤ room.upper 1 - room.lower 1) :
    ∃ placed : Fin n → Atom P,
      (∀ j, (t j).kind = .input ∨ (t j).kind = .output → placed j = (t j).source) ∧
      (∀ j, (placed j).tile = (t j).source.tile ∧ (placed j).height = (t j).source.height ∧
        (t j).source.height < (M : ℕ) ∧ footprintCharge M movie (placed j) = footprintCharge M movie (t j).source) ∧
      (∀ j, ArrayTrack.RoomFits M movie scale room width gap (t j) (placed j)) ∧
      Pairwise (fun j k => (arrayFootprint movie (placed j) scale).SeparatedBy
        (arrayFootprint movie (placed k) scale) (gap : ℤ)) ∧
      ((Finset.univ.filter fun j => (t j).kind = .input).image fun j => (placed j).carrier) = A.carriers ∧
      ((Finset.univ.filter fun j => (t j).kind = .output).image fun j => (placed j).carrier) = B.carriers := by
  let I : Finset (Fin n) := Finset.univ
  let key (j : Fin n) := (t j).source.carrier
  have hInVal := ArrayTrack.input_carriers_val M A I t hInput
  have hOutVal := ArrayTrack.output_carriers_val M B I t hOutput
  obtain ⟨hInImage, hInInj⟩ := A.carriers_of_keyInventory (I.filter fun j => (t j).kind = .input) key hInVal
  obtain ⟨hOutImage, hOutInj⟩ := B.carriers_of_keyInventory (I.filter fun j => (t j).kind = .output) key hOutVal
  have hFits (j : Fin n) (hj : (t j).kind = .input ∨ (t j).kind = .output) :
      ArrayTrack.RoomFits M movie scale room width gap (t j) (t j).source := by
    rcases hj with hj | hj
    · exact ArrayTrack.input_roomFits M A I t hInput room width gap hInputSlots j (Finset.mem_univ _) hj
    · exact ArrayTrack.output_roomFits M B I t hOutput room width gap hOutputSlots j (Finset.mem_univ _) hj (hHeight j)
  have hCross (j k : Fin n) (hj : (t j).kind = .input) (hk : (t k).kind = .output) :
      (arrayFootprint movie (t j).source scale).SeparatedBy (arrayFootprint movie (t k).source scale) (gap : ℤ) := by
    have hNe : ((t j).birthRow M).val ≠ ((t k).birthRow M).val := by
      intro he
      have hj0 := ((t j).birthRow_eq_zero_iff M).mpr hj
      have hk0 := (Fin.ext he).symm.trans hj0
      have hki := ((t k).birthRow_eq_zero_iff M).mp hk0
      simp only [hk, reduceCtorEq] at hki
    exact arrayGridStrip_separated_inside room 0 width _ _ gap hNe _ _
      (hFits j (Or.inl hj) 0 _ (Or.inl rfl)) (hFits k (Or.inr hk) 0 _ (Or.inl rfl))
  have hFixedSep (j k : Fin n) (hne : j ≠ k)
      (hj : (t j).kind = .input ∨ (t j).kind = .output)
      (hk : (t k).kind = .input ∨ (t k).kind = .output) :
      (arrayFootprint movie (t j).source scale).SeparatedBy (arrayFootprint movie (t k).source scale) (gap : ℤ) := by
    rcases hj with hj | hj <;> rcases hk with hk | hk
    · have hJ := ArrayTrack.input_source_readback M A I t hInput j (Finset.mem_univ _) hj
      have hK := ArrayTrack.input_source_readback M A I t hInput k (Finset.mem_univ _) hk
      have hKey : key j ≠ key k := fun he => hne (hInInj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩) he)
      have hFj : arrayFootprint movie (t j).source scale = arrayFootprint movie (A.atom (key j)) scale :=
        (congrArg (fun a => arrayFootprint movie a scale) hJ.2).trans rfl
      have hFk : arrayFootprint movie (t k).source scale = arrayFootprint movie (A.atom (key k)) scale :=
        (congrArg (fun a => arrayFootprint movie a scale) hK.2).trans rfl
      rw [hFj, hFk]
      exact hInputSep hJ.1 hK.1 hKey
    · exact hCross j k hj hk
    · obtain ⟨axis, hh⟩ := hCross k j hk hj
      exact ⟨axis, hh.symm⟩
    · have hJ := ArrayTrack.output_source_readback M B I t hOutput j (Finset.mem_univ _) hj (hHeight j)
      have hK := ArrayTrack.output_source_readback M B I t hOutput k (Finset.mem_univ _) hk (hHeight k)
      have hKey : key j ≠ key k := fun he => hne (hOutInj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩) he)
      have hFj : arrayFootprint movie (t j).source scale = arrayFootprint movie (B.atom (key j)) scale :=
        (congrArg (fun a => arrayFootprint movie a scale) hJ.2).trans rfl
      have hFk : arrayFootprint movie (t k).source scale = arrayFootprint movie (B.atom (key k)) scale :=
        (congrArg (fun a => arrayFootprint movie a scale) hK.2).trans rfl
      rw [hFj, hFk]
      exact hOutputSep hJ.1 hK.1 hKey
  obtain ⟨placed, hFixed, hPlace, hFit, hSep⟩ := exists_arrayTrackPlacement_with_fixed_ends M movie hM
    n scale gap width ha room t hWide hDepth hRows hCols hFits hFixedSep
  have hKey (j : Fin n) (hj : (t j).kind = .input ∨ (t j).kind = .output) :
      (placed j).carrier = key j := congrArg Atom.carrier (hFixed j hj)
  refine ⟨placed, hFixed, ?_, hFit, hSep, ?_, ?_⟩
  · intro j
    refine ⟨(hPlace j).1, (hPlace j).2.1, hHeight j, ?_⟩
    have h := footprintCharge_anchor_congr M movie (t j).source (placed j).anchor (hPlace j).2.2
    rw [← h]
    unfold footprintCharge
    rw [(hPlace j).1]
  · calc
      _ = (I.filter fun j => (t j).kind = .input).image key := by
        apply Finset.image_congr
        intro j hj
        exact hKey j (Or.inl (Finset.mem_filter.mp hj).2)
      _ = A.carriers := hInImage
  · calc
      _ = (I.filter fun j => (t j).kind = .output).image key := by
        apply Finset.image_congr
        intro j hj
        exact hKey j (Or.inr (Finset.mem_filter.mp hj).2)
      _ = B.carriers := hOutImage

end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.exists_outsideArrayTrackPlacement_with_fixed_ends_p2mProof_57c1dfd1c873 := @ContinuousRectangleTilings.ProjectedArray.exists_outsideArrayTrackPlacement_with_fixed_ends_p2mProof_57c1dfd1c873
