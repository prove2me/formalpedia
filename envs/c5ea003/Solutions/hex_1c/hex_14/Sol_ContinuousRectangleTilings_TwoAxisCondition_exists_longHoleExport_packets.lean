-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_longHoleExport_packets
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T04:26:25.13148+00:00
-- url     : https://prove2.me/submissions/6bdba621-478b-48e0-9f1a-a6e2af8aae6f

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
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_03.hex_7b.Def_RectangleTilingsFiniteChargeCatalogue
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Positive clearances between literal face windows and their carrier boxes. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings





namespace FatFaceFrame

variable {V : Type*} {cell : V → HalfOpenLatticeBox 3} {D : ℕ}







end FatFaceFrame



/-- Fat face requests may be placed with a genuine positive frame margin.
The lane count is chosen before the frame clearance or placement. -/
theorem TwoAxisCondition.exists_uniform_directedFacePackets_with_margin {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a)
    (haM : Nat.ModEq M a 1) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (Q : Finset (RectangleChargeRing P)) :
    ∃ K : ℕ, ∀ {V : Type} (cell : V → HalfOpenLatticeBox 3) {u v : V}
      (gap : ℕ) (W : OrientedFatFaceFrame cell (a * M + gap) u v)
      (q : RectangleChargeRing P), q ∈ Q →
      (∀ j, j ≠ W.frame.axis → 2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
        W.frame.box.upper j - W.frame.box.lower j) →
      ∃ T : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) q gap,
        ∀ k j, W.frame.box.lower j + (gap : ℤ) ≤ (T.boxes k).lower j ∧
          (T.boxes k).upper j + (gap : ℤ) ≤ W.frame.box.upper j := by
  obtain ⟨K, hK⟩ := hP.exists_uniform_directedFacePackets M a hMpos ha haM hM Q
  refine ⟨K, fun {V} cell {u v} gap W q hq hwide => ?_⟩
  let I := W.trim (a * M) gap le_rfl
  have hslots (j : Fin 3) (hj : j ≠ I.frame.axis) :
      ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ I.frame.box.upper j - I.frame.box.lower j := by
    change _ ≤ (W.frame.trim (a * M) gap le_rfl).box.upper j -
      (W.frame.trim (a * M) gap le_rfl).box.lower j
    rw [W.frame.trim_tangent_width (a * M) gap le_rfl hj]
    have hp := hwide j hj
    omega
  obtain ⟨T⟩ := hK cell I q hq gap hslots
  refine ⟨T, fun k j => ?_⟩
  have hsub : (T.boxes k).finsetCells ⊆ I.frame.box.finsetCells := fun _ hu =>
    T.inside (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hu⟩)
  have hpos (j : Fin 3) : (T.boxes k).lower j < (T.boxes k).upper j := by
    have h := (T.thickness k j).1
    omega
  have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hpos hsub j
  have hc := W.frame.trim_clearance (a * M) gap le_rfl j
  change _ ≤ I.frame.box.lower j ∧ I.frame.box.upper j + (gap : ℤ) ≤ _ at hc
  omega



end ContinuousRectangleTilings

end

/-! Positively export a non-transport long hole on its literal support. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem extrudedRegion_sdiff_set (i : Fin 4) (start : ℤ) (length : ℕ) (S T : Finset (Site 3)) :
    extrudedRegion i start length (S \ T) =
      extrudedRegion i start length S \ extrudedRegion i start length T := by
  ext u
  simp only [mem_extrudedRegion, Finset.mem_sdiff]
  tauto

/-- A bounded projected physical hole has one bounded positive
face packet of the opposite charge. Given the protected projected
filling, the full original wrapper leaves exactly the two literal
holes and keeps the whole normal support of the full packet. -/
theorem TwoAxisCondition.exists_longHoleExport_packets_p2mProof_553be2182005 {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (i : Fin 4) (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) :
    let Q := ContinuousRectangleTilings.deleteAxisPalette P i
    ∃ K : ℕ, ∀ (B cap physical : HalfOpenLatticeBox 3) (periodAxis : Fin 3) (gap : ℕ),
      ∀ (W : OrientedFatFaceFrame (fun b : Bool => if b then cap else B) (a * M + gap) false true),
      (∀ j, B.lower j ≤ B.upper j) → (M : ℤ) ∣ B.upper periodAxis - B.lower periodAxis →
      physical.finsetCells ⊆ B.finsetCells →
      Disjoint W.frame.box.finsetCells physical.finsetCells →
      (∀ j, j ≠ W.frame.axis → 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ W.frame.box.upper j - W.frame.box.lower j) →
      ∀ (start : ℤ) (length : ℕ), M ∣ length →
      ∃ T : DirectedFacePacket (K := K) Q (W.trim (a * M) gap le_rfl)
          (finiteRegionCharge Q physical.finsetCells) gap,
        let inside := B.finsetCells ∩ T.region
        let whole := extrudedRegion i start length B.finsetCells
        let hole := extrudedRegion i start length physical.finsetCells
        let exportedPort := extrudedRegion i start length inside
        FiniteRegionTiling P (extrudedRegion i start length T.region) ∧
        Disjoint hole exportedPort ∧ (hole ∪ exportedPort) ⊆ whole ∧
        finiteRegionCharge Q (B.finsetCells \ (physical.finsetCells ∪ inside)) = 0 ∧
        (FiniteRegionTiling Q (B.finsetCells \ (physical.finsetCells ∪ inside)) →
          FiniteRegionTiling P (whole \ (hole ∪ exportedPort))) := by
  intro Q
  have hQ : TwoAxisCondition Q := hP.deleteAxisPalette i
  have hMQ : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M := by
    intro R hR j
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
    exact hM S hS (i.succAbove j)
  obtain ⟨K, hK⟩ := hQ.exists_uniform_directedFacePackets_with_margin M a hMpos ha haM hMQ
    (boxChargeCatalogueThree Q M)
  refine ⟨K, fun B cap physical periodAxis gap W hB hPeriod hSub hClear hw start length hLength => ?_⟩
  let q := finiteRegionCharge Q physical.finsetCells
  have hq : q ∈ boxChargeCatalogueThree Q M :=
    hQ.latticeBoxCharge_mem_catalogue_three M hMpos hMQ physical
  obtain ⟨T, hT⟩ := hK _ gap W q hq hw
  let inside := B.finsetCells ∩ T.region
  have hPsub : T.region ⊆ W.frame.box.finsetCells := by
    intro u hu
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hu
    apply (W.frame.box.mem_finsetCells_iff u).mpr
    intro j
    have h := ((T.boxes k).mem_finsetCells_iff u).mp hk j
    have hh := hT k j
    exact ⟨by omega, by omega⟩
  have hd : Disjoint physical.finsetCells inside :=
    hClear.symm.mono_right (Finset.inter_subset_right.trans hPsub)
  have hInside : inside ⊆ B.finsetCells := Finset.inter_subset_left
  have hFillSub : physical.finsetCells ∪ inside ⊆ B.finsetCells :=
    Finset.union_subset hSub hInside
  have hQ₀ := hQ.finiteRegionCharge_periodicSide_three M hMQ B hB periodAxis hPeriod
  have hp : finiteRegionCharge Q inside = -q := T.sourceCharge
  have hq0 : finiteRegionCharge Q (B.finsetCells \ (physical.finsetCells ∪ inside)) = 0 := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hFillSub, hQ₀,
      finiteRegionCharge_union _ _ _ hd, hp]
    change 0 - (q + -q) = 0
    simp
  have hdvd : ∀ R ∈ P, (R i : ℕ) ∣ length := fun R hR => (hM R hR i).trans hLength
  have hExtrude (A V : Finset (Site 3)) (h : A ⊆ V) :
      extrudedRegion i start length A ⊆ extrudedRegion i start length V := by
    intro u hu
    obtain ⟨h₁, h₂, h₃⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨h₁, h₂, h h₃⟩
  refine ⟨T, T.positive.extruded i start length hdvd, extrudedRegion_disjoint i start length hd,
    Finset.union_subset (hExtrude _ _ hSub) (hExtrude _ _ hInside), hq0, ?_⟩
  intro hFill
  have hLift := hFill.extruded i start length hdvd
  rw [extrudedRegion_sdiff_set] at hLift
  have hUnion : extrudedRegion i start length (physical.finsetCells ∪ inside) =
      extrudedRegion i start length physical.finsetCells ∪ extrudedRegion i start length inside := by
    ext u
    simp only [mem_extrudedRegion, Finset.mem_union]
    tauto
  rwa [hUnion] at hLift

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_longHoleExport_packets_p2mProof_553be2182005 := @ContinuousRectangleTilings.TwoAxisCondition.exists_longHoleExport_packets_p2mProof_553be2182005
