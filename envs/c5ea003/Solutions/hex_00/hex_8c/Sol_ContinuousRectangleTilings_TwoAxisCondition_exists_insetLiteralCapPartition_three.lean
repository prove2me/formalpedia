-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_insetLiteralCapPartition_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:03:18.284644+00:00
-- url     : https://prove2.me/submissions/96b3fc00-238b-4da9-be2d-a73107a1d7b1

import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_18.hex_5b.Def_RectangleTilingsUniformSingleMovePhase
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_12.hex_cd.Def_RectangleTilingsInsetLiteralCapPartition
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_94.hex_29.Def_RectangleTilingsPrivateCapProducerGeometry
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_49.hex_1a.Def_RectangleTilingsInsetPhaseCapGrid
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_1a.hex_aa.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_insetPhaseCapGridPieces_three

/-! Choose each stationary collar inside the actual ambient box. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.HalfOpenLatticeBox

theorem isNestedIn_of_nonempty_box_subset {d : ℕ} {B A : HalfOpenLatticeBox d}
    (hB : ∀ j, B.lower j < B.upper j) (hSub : B.finsetCells ⊆ A.finsetCells) :
    B.IsNestedIn A := by
  have hl : B.lower ∈ B.finsetCells := (B.mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hB j⟩)
  let last : Site d := fun j => B.upper j - 1
  have hu : last ∈ B.finsetCells := (B.mem_finsetCells_iff _).mpr (fun j => by
    have h := hB j
    change B.lower j ≤ B.upper j - 1 ∧ B.upper j - 1 < B.upper j
    omega)
  intro j
  have h := (A.mem_finsetCells_iff _).mp (hSub hu) j |>.2
  change B.upper j - 1 < A.upper j at h
  exact ⟨((A.mem_finsetCells_iff _).mp (hSub hl) j).1, (hB j).le, by omega⟩

end ContinuousRectangleTilings.HalfOpenLatticeBox

namespace ContinuousRectangleTilings.StationaryColumnCollar









end ContinuousRectangleTilings.StationaryColumnCollar

end

/-! A box that covers or avoids a literal phase cap has an exact cap
readback using its own lateral enclosure. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem tailPrismBox_sdiff_covering_boxes {ι : Type} (I : Finset ι)
    (R : ι → HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2) (start : ℤ) (height : ℕ)
    (hShape : ∀ i ∈ I, ((R i).upper 0 ≤ start ∨ start + (height : ℤ) ≤ (R i).lower 0) ∨
      (R i).lower 0 ≤ start ∧ start + (height : ℤ) ≤ (R i).upper 0) :
    let active := I.filter fun i => (R i).lower 0 ≤ start ∧ start + (height : ℤ) ≤ (R i).upper 0
    let prism := fun C => (tailPrismBox start height C).finsetCells
    prism B \ I.biUnion (fun i => (R i).finsetCells) =
      prism B \ active.biUnion (fun i => prism (tailLatticeBox (R i))) := by
  intro active prism
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hu, hOld⟩
    refine ⟨hu, ?_⟩
    rintro ⟨i, hi, hv⟩
    obtain ⟨hI, hLo, hHi⟩ := Finset.mem_filter.mp hi
    change u ∈ (tailPrismBox start height (tailLatticeBox (R i))).finsetCells at hv
    rw [← tailPrismCells_box, mem_tailPrismCells] at hv
    apply hOld
    refine ⟨i, hI, ((R i).mem_finsetCells_iff u).mpr ?_⟩
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact ⟨hLo.trans hv.1, hv.2.1.trans_le hHi⟩
    · exact ((tailLatticeBox (R i)).mem_finsetCells_iff _).mp hv.2.2 k
  · rintro ⟨hu, hReserve⟩
    refine ⟨hu, ?_⟩
    rintro ⟨i, hi, hv⟩
    change u ∈ (tailPrismBox start height B).finsetCells at hu
    rw [← tailPrismCells_box, mem_tailPrismCells] at hu
    have hCell := ((R i).mem_finsetCells_iff u).mp hv
    have h := hCell 0
    rcases hShape i hi with (hBelow | hAbove) | hCover
    · omega
    · omega
    · apply hReserve
      refine ⟨i, Finset.mem_filter.mpr ⟨hi, hCover⟩, ?_⟩
      change u ∈ (tailPrismBox start height (tailLatticeBox (R i))).finsetCells
      rw [← tailPrismCells_box, mem_tailPrismCells]
      exact ⟨hu.1, hu.2.1, ((tailLatticeBox (R i)).mem_finsetCells_iff _).mpr (fun k => hCell k.succ)⟩





end ContinuousRectangleTilings

end

/-! Split one literal phase cap into positive ordinary pieces and its actual
uncovered corners. The cap may have depth zero when its phase meets the wall. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical





theorem TwoAxisCondition.exists_insetLiteralCapPartition_three_p2mProof_eacf89fc10e2 {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ M) :
    ∃ minimum : ℕ, ∀ {ι : Type} (A B : HalfOpenLatticeBox 2) (I : Finset ι)
      (R : ι → HalfOpenLatticeBox 3) (phase : Site 2) (mesh : ℕ),
    0 < mesh → minimum ≤ mesh → M ∣ mesh →
    (∀ j, (mesh : ℤ) ≤ B.lower j - A.lower j ∧ (mesh : ℤ) ≤ A.upper j - B.upper j) →
    (∀ j, B.lower j - A.lower j < ((2 * mesh : ℕ) : ℤ) ∧ A.upper j - B.upper j < ((2 * mesh : ℕ) : ℤ)) →
    (∀ j, B.lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ B.upper j ≡ phase j [ZMOD (mesh : ℤ)]) →
    (∀ j, ((2 * mesh : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
    ∀ (cut : ℤ) (height : ℕ) (upper : Bool), (height = 0 ∨ minimum ≤ height) →
    let cap := inwardCapPrism cut height (!upper) A
    (∀ i ∈ I, ((R i).upper 0 ≤ cap.lower 0 ∨ cap.upper 0 ≤ (R i).lower 0) ∨
      (R i).lower 0 ≤ cap.lower 0 ∧ cap.upper 0 ≤ (R i).upper 0) →
    (∀ i ∈ I, (R i).lower 0 ≤ cap.lower 0 → cap.upper 0 ≤ (R i).upper 0 →
      ∀ j, (tailLatticeBox (R i)).lower j ∈ insetPhaseCapCuts A B phase mesh j ∧
        (tailLatticeBox (R i)).upper j ∈ insetPhaseCapCuts A B phase mesh j) →
    Nonempty (InsetLiteralCapPartition P A B I R phase mesh cut height upper) := by
  obtain ⟨minimum, grid⟩ := hP.exists_insetPhaseCapGridPieces_three M hM
  refine ⟨minimum, ?_⟩
  intro ι A B I R phase mesh hp hm hd hInset hNear hPhase hWidth cut height upper hh cap hShape hReserve
  by_cases hz : height = 0
  · subst height
    exact ⟨InsetLiteralCapPartition.empty P A B I R phase mesh cut upper⟩
  let start := if !upper then cut - (height : ℤ) else cut
  let prism := fun C : HalfOpenLatticeBox 2 => (tailPrismBox start height C).finsetCells
  let active := I.filter (fun i => (R i).lower 0 ≤ start ∧ start + (height : ℤ) ≤ (R i).upper 0)
  have hLevels (i : ι) (hi : i ∈ active) (j : Fin 2) := by
    obtain ⟨hI, hL, hU⟩ := Finset.mem_filter.mp hi
    exact hReserve i hI hL hU j
  obtain ⟨ordinary, corners, hCount, hCorner, hPair, hApart, hCover, hPositive⟩ :=
    grid A B active (fun i => tailLatticeBox (R i)) phase mesh hp hm hd hInset hNear hPhase hWidth
      hLevels start height (hh.resolve_left hz)
  have hExact : (ordinary ∪ corners).biUnion prism = cap.finsetCells \ I.biUnion (fun i => (R i).finsetCells) := by
    rw [hCover]
    exact (tailPrismBox_sdiff_covering_boxes I R A start height hShape).symm
  have hBase : ∀ C ∈ corners, prism C ⊆ cap.finsetCells \ I.biUnion (fun i => (R i).finsetCells) := by
    intro C hC u hu
    rw [← hExact]
    exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_union_right _ hC, hu⟩
  have hVertical : start < start + (height : ℤ) := by
    have h : (0 : ℤ) < (height : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hz)
    omega
  have hLift (C : HalfOpenLatticeBox 2) (v : Site 2) (hv : v ∈ C.finsetCells) :
      Fin.cons (α := fun _ : Fin 3 => ℤ) start v ∈ prism C := by
    change _ ∈ (tailPrismBox start height C).finsetCells
    rw [← tailPrismCells_box, mem_tailPrismCells]
    exact ⟨le_rfl, hVertical, hv⟩
  have hLower : ∀ C ∈ corners, C.IsNestedIn A := by
    intro C hC
    apply HalfOpenLatticeBox.isNestedIn_of_nonempty_box_subset
      (fun j => sub_pos.mp ((Int.natCast_pos.mpr hp).trans_le ((hCorner C hC).2.1 j).2.1))
    intro v hv
    have hu := (Finset.mem_sdiff.mp (hBase C hC (hLift C v hv))).1
    change _ ∈ (tailPrismBox start height A).finsetCells at hu
    rw [← tailPrismCells_box, mem_tailPrismCells] at hu
    exact hu.2.2
  refine ⟨⟨ordinary.biUnion prism, corners, hCount, hPositive,
    (fun C hC => ⟨(hCorner C hC).1, (hCorner C hC).2.1, hLower C hC⟩),
    ?_, ?_, ?_, ?_⟩⟩
  · intro C hC D hD hne
    exact Finset.disjoint_left.mpr fun v hCv hDv =>
      Finset.disjoint_left.mp (hPair (Finset.mem_union_right _ hC) (Finset.mem_union_right _ hD) hne)
        (hLift C v hCv) (hLift D v hDv)
  · intro C hC i hi hL hU
    apply Finset.disjoint_left.mpr
    intro v hCv hv
    let u : Site 3 := Fin.cons (α := fun _ : Fin 3 => ℤ) start v
    have hd := (Finset.mem_sdiff.mp (hBase C hC (hLift C v hCv))).2
    apply hd
    refine Finset.mem_biUnion.mpr ⟨i, hi, ((R i).mem_finsetCells_iff u).mpr ?_⟩
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact ⟨hL, hVertical.trans_le hU⟩
    · exact ((tailLatticeBox (R i)).mem_finsetCells_iff v).mp hv k
  · intro C hC
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨D, hD, hd⟩ := Finset.mem_biUnion.mp hu
    exact Finset.disjoint_left.mp (hPair (Finset.mem_union_left _ hD) (Finset.mem_union_right _ hC)
      (fun he => Finset.disjoint_left.mp hApart (he ▸ hD) hC)) hd hv
  · change ordinary.biUnion prism ∪ corners.biUnion prism =
      cap.finsetCells \ I.biUnion (fun i => (R i).finsetCells)
    rw [← Finset.union_biUnion]
    exact hExact

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_insetLiteralCapPartition_three_p2mProof_eacf89fc10e2 := @ContinuousRectangleTilings.TwoAxisCondition.exists_insetLiteralCapPartition_three_p2mProof_eacf89fc10e2
