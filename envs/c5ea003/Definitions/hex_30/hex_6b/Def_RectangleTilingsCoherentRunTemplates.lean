-- Prove2me | Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
-- name    : RectangleTilingsCoherentRunTemplates
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:57:26.695786+00:00
-- url     : https://prove2.me/theorems/306b5d93-0029-5c7e-8f2d-170fe80b85df
-- title:
--   RectangleTilingsCoherentRunTemplates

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_c8.hex_fd.Def_RectangleTilingsMacroFatness
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_47.hex_55.Def_RectangleTilingsActualCarrierClasses

/-!
# Short-side preserving run templates for actual aligned carrier classes

The selector retains every short coordinate whole. Since an actual
stationary fringe has at most two macro meshes, choosing the bounded-core
threshold above two meshes forces each nonzero run to use a genuinely
variable axis. The already proved common-normal-interval geometry then
applies to every such run, inside its literal original support.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem exists_bounded_run_split_preserving_short (M base h0 N : ℕ) (hM : 0 < M)
    (hbase : h0 ≤ base) (hN : h0 ≤ N) :
    ∃ r q : ℕ, N = r + M * q ∧ h0 ≤ r ∧ r < base + M + h0 ∧
      (q = 0 ∨ h0 ≤ M * q) ∧ (N < base + M + h0 → q = 0) := by
  by_cases hshort : N < base + M + h0
  · exact ⟨N, 0, by simp, hN, hshort, Or.inl rfl, fun _ => rfl⟩
  · obtain ⟨r, q, heq, hlow, hhigh, htail⟩ := exists_bounded_run_split M base h0 N hM hbase hN
    exact ⟨r, q, heq, hlow, hhigh, htail, fun h => (hshort h).elim⟩

theorem ActualAlignedFiber.fringe_le_two_mesh {d : ℕ} {mark : Site d → Fin d → Prop}
    {R : Box d} {phase : Offset R} {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber mark R phase S chart) (meshBound : ℕ)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) :
    ∀ i, (T.family.fringe i : ℕ) ≤ 2 * meshBound := by
  intro i
  have hbox := congrArg (fun B : HalfOpenLatticeBox d => B.upper i - B.lower i)
    (T.copy_box T.family.zeroIndex)
  simp only [AlignedAnchorClass.copyBox, runGeometryBox, add_sub_cancel_left] at hbox
  have hw := T.shape_width i
  have hR0 : (0 : ℤ) ≤ (R i : ℤ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_right hw hR0
  norm_num only [Nat.cast_one, one_mul] at hm
  have hRbound : (R i : ℤ) ≤ (meshBound : ℤ) := by exact_mod_cast hmesh i
  change (T.family.fringe i : ℤ) =
    (offsetVector phase i + ((T.lower + offsetVector T.family.zeroIndex) i + T.shape.upper i + 1) * (R i : ℤ)) -
      (offsetVector phase i + ((T.lower + offsetVector T.family.zeroIndex) i + T.shape.lower i) * (R i : ℤ)) at hbox
  have he : (T.family.fringe i : ℤ) = (T.shape.upper i - T.shape.lower i + 1) * (R i : ℤ) := by
    calc
      _ = _ := hbox
      _ = _ := by ring
  have hbound : (T.family.fringe i : ℤ) ≤ 2 * (meshBound : ℤ) := by
    rw [he]
    calc
      _ = (T.shape.upper i - T.shape.lower i) * (R i : ℤ) + (R i : ℤ) := by ring
      _ ≤ (R i : ℤ) + (R i : ℤ) := by omega
      _ ≤ _ := by omega
  exact_mod_cast hbound

structure VariableRunTemplate {d : ℕ} (C : AlignedAnchorClass d) (M base h0 : ℕ) where
  core : Fin d → ℕ
  tails : Fin d → ℕ
  side_eq : ∀ i, (C.fringe i : ℕ) * (C.count i : ℕ) = core i + M * tails i
  bounds : ∀ i, h0 ≤ core i ∧ core i < base + M + h0 ∧ (tails i = 0 ∨ h0 ≤ M * tails i)
  short_preserved : ∀ i, (C.fringe i : ℕ) * (C.count i : ℕ) < base + M + h0 → tails i = 0
  active_variable : ∀ i, tails i ≠ 0 → 1 < (C.count i : ℕ)

theorem exists_variableRunTemplate {d : ℕ} (C : AlignedAnchorClass d) (M base h0 : ℕ)
    (hM : 0 < M) (hbase : h0 ≤ base) (hfat : ∀ i, h0 ≤ (C.fringe i : ℕ))
    (hfringe : ∀ i, (C.fringe i : ℕ) ≤ base) :
    Nonempty (VariableRunTemplate C M base h0) := by
  have hex (i : Fin d) := exists_bounded_run_split_preserving_short M base h0
    ((C.fringe i : ℕ) * (C.count i : ℕ)) hM hbase (by
      have hc : 1 ≤ (C.count i : ℕ) := (C.count i).property
      exact (hfat i).trans (by nlinarith))
  choose r q hside hlow hhigh htail hshort using hex
  refine ⟨{
    core := r
    tails := q
    side_eq := hside
    bounds := fun i => ⟨hlow i, hhigh i, htail i⟩
    short_preserved := hshort
    active_variable := ?_ }⟩
  intro i hq
  by_contra hcount
  have hc : (C.count i : ℕ) = 1 := by
    have hp : 0 < (C.count i : ℕ) := (C.count i).property
    omega
  apply hq
  apply hshort i
  rw [hc, Nat.mul_one]
  exact (hfringe i).trans_lt (by omega)

theorem exists_actual_variableRunTemplate {d nearFactor gap meshBound : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site d) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (M base h0 : ℕ)
    (hM : 0 < M) (hbase : h0 ≤ base) (hmeshBase : 2 * meshBound ≤ base)
    (hfat : ∀ i, h0 ≤ ((localCatalogueFamily F x R phase reach margin hexcl owner q).family.fringe i : ℕ)) :
    Nonempty (VariableRunTemplate
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family M base h0) := by
  let T := localCatalogueFamily F x R phase reach margin hexcl owner q
  exact exists_variableRunTemplate T.family M base h0 hM hbase hfat
    (fun i => (T.fringe_le_two_mesh meshBound hmesh i).trans hmeshBase)

namespace VariableRunTemplate

variable {d M base h0 : ℕ} {C : AlignedAnchorClass d} (T : VariableRunTemplate C M base h0)

theorem assembled_box : C.assembledBox = runGeometryBox C.origin (fun i => T.core i + M * T.tails i) := by
  apply HalfOpenLatticeBox.ext
  · rfl
  · funext i
    change C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ) =
      C.origin i + ((T.core i + M * T.tails i : ℕ) : ℤ)
    rw [T.side_eq i]

def rod (i : Fin d) : HalfOpenLatticeBox d :=
  runGeometryRod C.origin T.core (fun j => M * T.tails j) i

theorem rod_subset (i : Fin d) : (T.rod i).cells ⊆ C.assembledBox.cells := by
  rw [T.assembled_box]
  simpa only [rod, runGeometryPiece_single] using runGeometryPiece_subset
    C.origin T.core (fun j => M * T.tails j) (runSingleVariant i)

theorem rod_normal_length (i : Fin d) :
    (T.rod i).upper i = (T.rod i).lower i + ((M * T.tails i : ℕ) : ℤ) := by
  simp only [rod, runGeometryRod, runGeometryBox, Function.update_self]

theorem rod_nonempty (h0pos : 0 < h0) (hMpos : 0 < M) (i : Fin d) (hi : T.tails i ≠ 0) :
    (T.rod i).cells.Nonempty := by
  refine ⟨(T.rod i).lower, fun j => ⟨le_rfl, ?_⟩⟩
  change _ < _ + ((Function.update T.core i (M * T.tails i) j : ℕ) : ℤ)
  apply lt_add_of_pos_right
  have hp : 0 < Function.update T.core i (M * T.tails i) j := by
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self]
      exact Nat.mul_pos hMpos (Nat.pos_of_ne_zero hi)
    · simpa only [Function.update_of_ne hji] using h0pos.trans_le (T.bounds j).1
  exact_mod_cast hp

theorem core_side_dvd (A : Box d)
    (hfringe : ∀ i, (A i : ℕ) ∣ (C.fringe i : ℕ)) (hM : ∀ i, (A i : ℕ) ∣ M) :
    ∀ i, (A i : ℕ) ∣ T.core i := by
  intro i
  exact run_core_dvd_of_dvd (T.side_eq i) (dvd_mul_of_dvd_left (hfringe i) _) (hM i)

theorem rod_originalGridTiling {P : Finset (Box d)} (A : ↥P)
    (hfringe : ∀ i, (A.val i : ℕ) ∣ (C.fringe i : ℕ))
    (hM : ∀ i, (A.val i : ℕ) ∣ M) (i : Fin d) :
    FiniteRegionTiling P (runGeometryCells (T.rod i)) := by
  have hcore := T.core_side_dvd A.val hfringe hM
  have hcells : (T.rod i).finsetCells = runGeometryCells (T.rod i) := by
    ext u; rw [HalfOpenLatticeBox.mem_finsetCells_iff, mem_runGeometryCells]
  rw [← hcells]
  obtain ⟨tiles, _, hd, hc⟩ := exists_multipleGridTiling (T.rod i) A (by
    intro j
    change _ ≤ _ + ((Function.update T.core i (M * T.tails i) j : ℕ) : ℤ)
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)) (by
    intro j
    change (A.val j : ℤ) ∣ (C.origin + (Pi.single i (T.core i : ℤ) : Site d)) j +
      ((Function.update T.core i (M * T.tails i) j : ℕ) : ℤ) -
        (C.origin + (Pi.single i (T.core i : ℤ) : Site d)) j
    rw [add_sub_cancel_left]
    have hdvd : (A.val j : ℕ) ∣ Function.update T.core i (M * T.tails i) j := by
      by_cases hji : j = i
      · subst j; simp only [Function.update_self]; exact dvd_mul_of_dvd_left (hM i) _
      · simpa only [Function.update_of_ne hji] using hcore j
    exact_mod_cast hdvd)
  exact ⟨tiles, hd, hc⟩

end VariableRunTemplate

/-- Every nonzero selected actual run inherits normal-line owner
constancy on its entire exact interval, from the actual refined class. -/
theorem actual_variable_run_normalOwnerInvariant {d nearFactor gap meshBound M base h0 : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site d) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (T : VariableRunTemplate
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family M base h0)
    (i : Fin d) (hi : T.tails i ≠ 0) :
    NormalOwnerInvariant F x (T.rod i) i :=
  (localCatalogueFamily_normalOwnerInvariant F x R phase reach margin hexcl owner q
    hmesh hreach i (T.active_variable i hi)).mono (T.rod_subset i)

theorem actual_variable_run_originalGridTiling {d nearFactor gap M base h0 : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site d) (q : LocalClassIndex F x R phase reach margin owner)
    (T : VariableRunTemplate
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family M base h0)
    {P : Finset (Box d)} (A : ↥P)
    (hAR : ∀ j, (A.val j : ℤ) ∣ (R j : ℤ)) (hM : ∀ j, (A.val j : ℕ) ∣ M) (i : Fin d) :
    FiniteRegionTiling P (runGeometryCells (T.rod i)) := by
  have hf := (localCatalogueFamily F x R phase reach margin hexcl owner q).fringe_dvd A.val hAR
  exact T.rod_originalGridTiling A (fun j => by exact_mod_cast hf j) hM i

theorem actual_variable_run_projected_neutral {nearFactor gap M base h0 : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (T : VariableRunTemplate
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family M base h0)
    {P : Finset (Box 4)} (A : ↥P)
    (hAR : ∀ j, (A.val j : ℤ) ∣ (R j : ℤ)) (hM : ∀ j, (A.val j : ℕ) ∣ M)
    (i : Fin 4) (z : ℤ) :
    finiteRegionCharge (deleteAxisPalette P i) (projectedRegionSlice i z (runGeometryCells (T.rod i))) = 0 :=
  finiteRegionCharge_projectedSlice_eq_zero P i z _
    (actual_variable_run_originalGridTiling F x R phase reach margin hexcl owner q T A hAR hM i).charge_eq_zero

end ContinuousRectangleTilings


