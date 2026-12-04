-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_positiveSelectedCapEscapeWithLead_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:53:32.081949+00:00
-- url     : https://prove2.me/submissions/44c134f0-e5d0-4799-ad1d-c14413540465

import Mathlib.Tactic.FinCases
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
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
import Definitions.hex_4c.hex_33.Def_RectangleTilingsCapCornerEscapeChain
import Definitions.hex_13.hex_17.Def_RectangleTilingsCapCornerLeadGeometry
import Definitions.hex_94.hex_29.Def_RectangleTilingsPrivateCapProducerGeometry
import Definitions.hex_92.hex_63.Def_RectangleTilingsCapCornerLeadTail
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_89.hex_38.Def_RectangleTilingsCapFourCellRelayChart
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_35.hex_15.Def_RectangleTilingsCapCornerEscapePlacement
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_a6.hex_d9.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveInsetCapFourCellRelay_three

/-! The corner escape is a literal four-cell chain. The narrow initial
column ends before the band, and the turn omits both its wall-strip overlap
and its final wide room. -/

set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours



attribute [local simp] cons3_one cons3_two







theorem capEscapeChainCell_fat (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide fat : ℕ) (reflected lowerWall : Bool)
    (hHeight : fat ≤ height) (hWide : fat ≤ wide)
    (hC : ∀ j, (fat : ℤ) ≤ C.upper j - C.lower j)
    (hColumn : if reflected then z + (height : ℤ) + fat ≤ cut else cut + (fat : ℤ) ≤ z)
    (hTurn : if lowerWall then C.upper 1 + (fat : ℤ) ≤ q 1 else q 1 + (wide : ℤ) + fat ≤ C.lower 1) :
    ∀ i j, (fat : ℤ) ≤ (capEscapeChainCell C q cut z height wide reflected lowerWall i).upper j -
      (capEscapeChainCell C q cut z height wide reflected lowerWall i).lower j := by
  have hH : (fat : ℤ) ≤ height := Int.ofNat_le.mpr hHeight
  have hW : (fat : ℤ) ≤ wide := Int.ofNat_le.mpr hWide
  intro i j
  fin_cases i
  · refine Fin.cases ?_ (fun k => ?_) j
    · cases reflected <;>
        simp [capEscapeChainCell, capEscapeInitialColumn] at hColumn ⊢ <;> omega
    · exact hC k
  · refine Fin.cases ?_ (fun k => ?_) j
    · simpa [capEscapeChainCell, tailPrismBox] using hH
    · fin_cases k
      · change (fat : ℤ) ≤ max (C.upper 0) (q 0 + wide) - min (C.lower 0) (q 0)
        have hmax := le_max_right (C.upper 0) (q 0 + (wide : ℤ))
        have hmin := min_le_right (C.lower 0) (q 0)
        omega
      · exact hC 1
  · refine Fin.cases ?_ (fun k => ?_) j
    · simpa [capEscapeChainCell, tailPrismBox] using hH
    · fin_cases k
      · simpa [capEscapeChainCell, capEscapeTrimmedTurn, tailPrismBox] using hW
      · cases lowerWall <;>
          simp [capEscapeChainCell, capEscapeTrimmedTurn, tailPrismBox] at hTurn ⊢ <;> omega
  · refine Fin.cases ?_ (fun _ => ?_) j
    · simpa [capEscapeChainCell, tailPrismBox] using hH
    · simpa [capEscapeChainCell, tailPrismBox, square] using hW


theorem capEscapeChainCell_contacts (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide fat : ℕ) (reflected lowerWall : Bool)
    (hHeight : fat ≤ height) (hWide : fat ≤ wide)
    (hC : ∀ j, (fat : ℤ) ≤ C.upper j - C.lower j) :
    FatRectangularFaceAdjacent fat
      (capEscapeChainCell C q cut z height wide reflected lowerWall 0)
      (capEscapeChainCell C q cut z height wide reflected lowerWall 1) ∧
    FatRectangularFaceAdjacent fat
      (capEscapeChainCell C q cut z height wide reflected lowerWall 1)
      (capEscapeChainCell C q cut z height wide reflected lowerWall 2) ∧
    FatRectangularFaceAdjacent fat
      (capEscapeChainCell C q cut z height wide reflected lowerWall 2)
      (capEscapeChainCell C q cut z height wide reflected lowerWall 3) := by
  let F := capEscapeChainCell C q cut z height wide reflected lowerWall
  have hH : (fat : ℤ) ≤ height := Int.ofNat_le.mpr hHeight
  have hW : (fat : ℤ) ≤ wide := Int.ofNat_le.mpr hWide
  have hC0 := hC 0
  have hC1 := hC 1
  have hmax := le_max_right (C.upper 0) (q 0 + (wide : ℤ))
  have hmaxC := le_max_left (C.upper 0) (q 0 + (wide : ℤ))
  have hmin := min_le_right (C.lower 0) (q 0)
  have hminC := min_le_left (C.lower 0) (q 0)
  refine ⟨⟨0, ?_, ?_⟩, ⟨2, ?_, ?_⟩, ⟨2, ?_, ?_⟩⟩
  · cases reflected <;> simp [capEscapeChainCell, capEscapeInitialColumn, tailPrismBox]
  · intro j hj
    fin_cases j
    · exact (hj rfl).elim
    all_goals simp [capEscapeChainCell, capEscapeInitialColumn, capEscapeWallStrip, tailPrismBox]
    all_goals omega
  · cases lowerWall <;> simp [capEscapeChainCell, capEscapeTrimmedTurn, capEscapeWallStrip, tailPrismBox]
  · intro j hj
    fin_cases j
    · simpa [capEscapeChainCell, capEscapeTrimmedTurn, capEscapeWallStrip, tailPrismBox] using hH
    · simp [capEscapeChainCell, capEscapeTrimmedTurn, capEscapeWallStrip, tailPrismBox]
      omega
    · exact (hj rfl).elim
  · cases lowerWall <;> simp [capEscapeChainCell, capEscapeTrimmedTurn, tailPrismBox, square]
  · intro j hj
    fin_cases j
    · simpa [capEscapeChainCell, capEscapeTrimmedTurn, tailPrismBox, square] using hH
    · simpa [capEscapeChainCell, capEscapeTrimmedTurn, tailPrismBox, square] using hW
    · exact (hj rfl).elim

end ContinuousRectangleTilings

end

/-! Exact cap/body/outgoing-layer separation for the actual four cells.
All claims use their literal normal endpoints, including both orientations. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem capEscapeChainCell_normal_bounds (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide : ℕ) (upper lowerWall : Bool)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z) :
    ∀ v, (if upper then z else cut) ≤ (capEscapeChainCell C q cut z height wide upper lowerWall v).lower 0 ∧
      (capEscapeChainCell C q cut z height wide upper lowerWall v).upper 0 ≤
        (if upper then cut else z + (height : ℤ)) := by
  have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  intro v
  fin_cases v <;> cases upper <;>
    simp [capEscapeChainCell, capEscapeInitialColumn, tailPrismBox] at hDirection ⊢ <;> omega







end ContinuousRectangleTilings

end

/-! Exact original-column, phase and neighborhood readbacks of the
disjoint four-cell corner relay. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem capEscapeInitialColumn_eq_inward (C : HalfOpenLatticeBox 2) (cut z : ℤ)
    (height depth : ℕ) (upper : Bool)
    (hDepth : if upper then z + (height : ℤ) = cut - depth else z = cut + (depth : ℤ)) :
    capEscapeInitialColumn C cut z height upper = inwardCapPrism cut depth upper C := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> refine Fin.cases ?_ (fun _ => ?_) j
  all_goals cases upper <;>
    simp [capEscapeInitialColumn, inwardCapPrism, tailPrismBox] at hDepth ⊢ <;> omega

theorem capEscapeChainCell_normal_phases (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide M : ℕ) (upper lowerWall : Bool)
    (hZ : z ≡ cut [ZMOD (M : ℤ)]) (hHeight : M ∣ height) :
    ∀ v, (capEscapeChainCell C q cut z height wide upper lowerWall v).lower 0 ≡ cut [ZMOD (M : ℤ)] ∧
      (capEscapeChainCell C q cut z height wide upper lowerWall v).upper 0 ≡ cut [ZMOD (M : ℤ)] := by
  have hH : (height : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hHeight)
  have hE : z + (height : ℤ) ≡ cut [ZMOD (M : ℤ)] := by simpa only [add_zero] using hZ.add hH
  have hSelf : cut ≡ cut [ZMOD (M : ℤ)] := Int.ModEq.refl cut
  intro v
  fin_cases v
  · cases upper
    · simpa [capEscapeChainCell, capEscapeInitialColumn] using And.intro hSelf hZ
    · simpa [capEscapeChainCell, capEscapeInitialColumn] using And.intro hE hSelf
  all_goals simpa [capEscapeChainCell, tailPrismBox] using And.intro hZ hE





end ContinuousRectangleTilings

end

/-! The added receiver lead changes only the outgoing normal endpoint.
The cap and its extended body still end on the actual period lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings

theorem capEscapeLeadCell_normal_bounds (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z) :
    ∀ v, (if upper then z - (lead : ℤ) else cut) ≤
        (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).lower 0 ∧
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).upper 0 ≤
        (if upper then cut else z + (height : ℤ) + lead) := by
  have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
  intro v
  by_cases hv : v = 3
  · simp only [capEscapeLeadCell, if_pos hv, (capEscapeLeadTail_endpoints q z height wide lead upper).1,
      (capEscapeLeadTail_endpoints q z height wide lead upper).2.1]
    cases upper <;> simp at hDirection ⊢ <;> omega
  · have hb := capEscapeChainCell_normal_bounds C q cut z height wide upper lowerWall hDirection v
    simp only [capEscapeLeadCell, if_neg hv]
    cases upper <;> simp at hb ⊢ <;> omega

theorem capEscapeLeadCell_normal_phases (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead M : ℕ) (upper lowerWall : Bool)
    (hStart : z ≡ cut [ZMOD (M : ℤ)]) (hHeight : M ∣ height) (hLead : M ∣ lead) :
    ∀ v, (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).lower 0 ≡ cut [ZMOD (M : ℤ)] ∧
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).upper 0 ≡ cut [ZMOD (M : ℤ)] := by
  have hH : (height : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hHeight)
  have hL : (lead : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hLead)
  have hEnd : z + (height : ℤ) ≡ cut [ZMOD (M : ℤ)] := by
    simpa only [add_zero] using hStart.add hH
  have hBefore : z - (lead : ℤ) ≡ cut [ZMOD (M : ℤ)] := by
    simpa only [sub_zero] using hStart.sub hL
  have hAfter : z + (height : ℤ) + lead ≡ cut [ZMOD (M : ℤ)] := by
    simpa only [add_zero] using hEnd.add hL
  intro v
  by_cases hv : v = 3
  · simp only [capEscapeLeadCell, if_pos hv, (capEscapeLeadTail_endpoints q z height wide lead upper).1,
      (capEscapeLeadTail_endpoints q z height wide lead upper).2.1]
    cases upper
    · simpa using And.intro hStart hAfter
    · simpa using And.intro hBefore hEnd
  · simpa only [capEscapeLeadCell, if_neg hv] using
      capEscapeChainCell_normal_phases C q cut z height wide M upper lowerWall hStart hHeight v

theorem capEscapeLead_separation (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead capHeight outputHeight : ℕ) (upper lowerWall : Bool)
    (hDir : if upper then z + (height : ℤ) ≤ cut else cut ≤ z) :
    let cap := (inwardCapPrism cut capHeight (!upper) C).finsetCells
    let cell := capEscapeLeadCell C q cut z height wide lead upper lowerWall
    let body := Finset.univ.biUnion (fun v => (cell v).finsetCells)
    let far := ((cell 3).farLayerBox 0 upper outputHeight).finsetCells
    Disjoint body cap ∧ Disjoint cap far ∧ Disjoint body far := by
  classical
  intro cap cell body far
  have capSide (u : Site 3) (hu : u ∈ cap) : if upper then cut ≤ u 0 else u 0 < cut := by
    have h := ((inwardCapPrism cut capHeight (!upper) C).mem_finsetCells_iff u).mp hu 0
    cases upper <;> simp [inwardCapPrism, tailPrismBox] at h ⊢ <;> omega
  have bodySide (u : Site 3) (hu : u ∈ body) :
      (if upper then z - (lead : ℤ) else cut) ≤ u 0 ∧
        u 0 < (if upper then cut else z + (height : ℤ) + lead) := by
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
    have hb := capEscapeLeadCell_normal_bounds C q cut z height wide lead upper lowerWall hDir v
    have h := ((cell v).mem_finsetCells_iff u).mp hv 0
    exact ⟨hb.1.trans h.1, h.2.trans_le hb.2⟩
  have farSide (u : Site 3) (hu : u ∈ far) :
      if upper then u 0 < z - (lead : ℤ) else z + (height : ℤ) + lead ≤ u 0 := by
    have h := (((cell 3).farLayerBox 0 upper outputHeight).mem_finsetCells_iff u).mp hu 0
    cases upper <;> simp [cell, capEscapeLeadCell, capEscapeLeadTail, HalfOpenLatticeBox.farLayerBox,
      HalfOpenLatticeBox.axisSlab, tailPrismBox, Nat.cast_add] at h ⊢ <;> omega
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
  · intro u hb hc
    have hc := capSide u hc
    have hb := bodySide u hb
    cases upper <;> simp at hc hb <;> omega
  · intro u hc hf
    have hc := capSide u hc
    have hf := farSide u hf
    have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
    have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
    cases upper <;> simp at hc hf hDir <;> omega
  · intro u hb hf
    have hb := bodySide u hb
    have hf := farSide u hf
    cases upper <;> simp at hb hf <;> omega

end ContinuousRectangleTilings

end

/-! Extend only the final receiver in the outgoing normal direction.
Its short sides and the other three cells are unchanged. The resulting
producer seed clears every earlier piece of its own relay by a late gap. -/

set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours



attribute [local simp] lead_cons3_one lead_cons3_two



theorem capEscapeLeadCell_pairwise (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z)
    (hTurn : if lowerWall then C.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.lower 1) :
    Pairwise fun v w => Disjoint
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).finsetCells
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall w).finsetCells := by
  classical
  intro v w hvw
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hp0 := ((capEscapeLeadCell C q cut z height wide lead upper lowerWall v).mem_finsetCells_iff p).mp hp 0
  have hp2 := ((capEscapeLeadCell C q cut z height wide lead upper lowerWall v).mem_finsetCells_iff p).mp hp 2
  have hq0 := ((capEscapeLeadCell C q cut z height wide lead upper lowerWall w).mem_finsetCells_iff p).mp hq 0
  have hq2 := ((capEscapeLeadCell C q cut z height wide lead upper lowerWall w).mem_finsetCells_iff p).mp hq 2
  fin_cases v <;> fin_cases w
  all_goals first | exact (hvw rfl).elim | skip
  all_goals cases upper <;> cases lowerWall <;>
    simp [capEscapeLeadCell, capEscapeLeadTail, capEscapeChainCell, capEscapeInitialColumn,
      capEscapeWallStrip, capEscapeTrimmedTurn, tailPrismBox, square, Nat.cast_add] at hp0 hp2 hq0 hq2 hDirection hTurn <;> omega
theorem capEscapeLeadCell_fat (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead fat : ℕ) (upper lowerWall : Bool)
    (hHeight : fat ≤ height) (hWide : fat ≤ wide)
    (hC : ∀ j, (fat : ℤ) ≤ C.upper j - C.lower j)
    (hColumn : if upper then z + (height : ℤ) + fat ≤ cut else cut + (fat : ℤ) ≤ z)
    (hTurn : if lowerWall then C.upper 1 + (fat : ℤ) ≤ q 1 else q 1 + (wide : ℤ) + fat ≤ C.lower 1) :
    ∀ v j, (fat : ℤ) ≤ (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).upper j -
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).lower j := by
  intro v j
  by_cases hv : v = 3
  · subst v
    simp only [capEscapeLeadCell]
    refine Fin.cases ?_ (fun k => ?_) j
    · have hh : (fat : ℤ) ≤ height := Int.ofNat_le.mpr hHeight
      have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
      cases upper <;> simp [capEscapeLeadTail, tailPrismBox, Nat.cast_add] <;> omega
    · simpa [capEscapeLeadTail, tailPrismBox, square] using Int.ofNat_le.mpr hWide
  · simpa only [capEscapeLeadCell, if_neg hv] using
      capEscapeChainCell_fat C q cut z height wide fat upper lowerWall hHeight hWide hC hColumn hTurn v j

theorem capEscapeLeadCell_contacts (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead fat : ℕ) (upper lowerWall : Bool)
    (hHeight : fat ≤ height) (hWide : fat ≤ wide)
    (hC : ∀ j, (fat : ℤ) ≤ C.upper j - C.lower j) :
    FatRectangularFaceAdjacent fat
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall 0)
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall 1) ∧
    FatRectangularFaceAdjacent fat
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall 1)
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall 2) ∧
    FatRectangularFaceAdjacent fat
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall 2)
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall 3) := by
  obtain ⟨h01, h12, _⟩ := capEscapeChainCell_contacts C q cut z height wide fat upper lowerWall hHeight hWide hC
  refine ⟨by simpa [capEscapeLeadCell] using h01, by simpa [capEscapeLeadCell] using h12, ?_⟩
  refine ⟨2, ?_, ?_⟩
  · cases lowerWall <;>
      simp [capEscapeLeadCell, capEscapeChainCell, capEscapeTrimmedTurn, capEscapeLeadTail, tailPrismBox, square]
  · intro j hj
    fin_cases j
    · have hh : (fat : ℤ) ≤ height := Int.ofNat_le.mpr hHeight
      have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
      cases upper <;>
        simp [capEscapeLeadCell, capEscapeChainCell, capEscapeLeadTail, tailPrismBox, Nat.cast_add] <;> omega
    · simpa [capEscapeLeadCell, capEscapeChainCell, capEscapeTrimmedTurn, capEscapeLeadTail, tailPrismBox, square] using hWide
    · exact (hj rfl).elim

end ContinuousRectangleTilings

end

/-! The union of actual common-phase pieces has zero projected charge,
even when some ribs, rooms and enclosures overlap. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.phaseAlignedBoxUnion_charge_zero_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    {ι : Type} (I : Finset ι) (W : ι → HalfOpenLatticeBox 3) (axis : Fin 3) (phase : ℤ)
    (hPhase : ∀ r ∈ I, (W r).lower axis ≡ phase [ZMOD (M : ℤ)] ∧
      (W r).upper axis ≡ phase [ZMOD (M : ℤ)]) :
    finiteRegionCharge P (I.biUnion fun r => (W r).finsetCells) = 0 := by
  classical
  let B (r : ↥I) := W r.val
  let J := (Finset.univ : Finset ↥I)
  let eqv := Fintype.equivFin ↥I
  let order (r : ↥I) : ℕ := (eqv r).val
  let G := ownedGridBoxes J B order
  have hRank : Function.Injective order := fun _ _ he => eqv.injective (Fin.ext he)
  have hRank' : ∀ r ∈ J, ∀ s ∈ J, ((B r).cells ∩ (B s).cells).Nonempty →
      order r = order s → r = s := fun _ _ _ _ _ he => hRank he
  have hGrid : (G.biUnion fun c => c.2.finsetCells) = I.biUnion (fun r => (W r).finsetCells) := by
    ext x
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨r, C⟩, hC, hx⟩
      have hOwn := owner_of_mem_ownedGridBox hC ((C.mem_finsetCells_iff x).mp hx)
      exact ⟨r.val, r.property, ((W r.val).mem_finsetCells_iff x).mpr hOwn.2.1⟩
    · rintro ⟨r, hr, hx⟩
      obtain ⟨c, hc, _⟩ := existsUnique_ownedGridBox hRank'
        ⟨⟨r, hr⟩, Finset.mem_univ _, ((W r).mem_finsetCells_iff x).mp hx⟩
      exact ⟨c, hc.1, (c.2.mem_finsetCells_iff x).mpr hc.2⟩
  have hApart : (G : Set (↥I × HalfOpenLatticeBox 3)).PairwiseDisjoint (fun c => c.2.finsetCells) := by
    intro c hc d hd hcd
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hcx := (c.2.mem_finsetCells_iff x).mp hx
    have hdx := (d.2.mem_finsetCells_iff x).mp hy
    have hOwn := owner_of_mem_ownedGridBox hc hcx
    obtain ⟨e, _, hUnique⟩ := existsUnique_ownedGridBox hRank' ⟨c.1, hOwn.1, hOwn.2.1⟩
    exact hcd ((hUnique c ⟨hc, hcx⟩).trans (hUnique d ⟨hd, hdx⟩).symm)
  rw [← hGrid]
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion hApart]
  apply Finset.sum_eq_zero
  intro c hc
  obtain ⟨hOwner, hCell, _⟩ := mem_ownedGridBoxes.mp hc
  have phase_of_cut (q : ℤ) (hq : q ∈ interactingBoxLevels J B c.1 axis) :
      q ≡ phase [ZMOD (M : ℤ)] := by
    obtain ⟨r, _, _, he | he⟩ := interactingBoxLevel_source hOwner hq
    · exact he.symm ▸ (hPhase r.val r.property).1
    · exact he.symm ▸ (hPhase r.val r.property).2
  have hl := phase_of_cut (c.2.lower axis) (hCell axis).1
  have hu := phase_of_cut (c.2.upper axis) (hCell axis).2.1
  have hd : (M : ℤ) ∣ c.2.upper axis - c.2.lower axis := Int.modEq_iff_dvd.mp (hl.trans hu.symm)
  exact hP.finiteRegionCharge_periodicSide_three M hM c.2
    (fun j => ((hCell j).2.2.1).le) axis hd

end ContinuousRectangleTilings

end

/-! Tile the literal cap and its selected four-cell escape through the
outgoing face of the extended receiver. The extra lead is periodic. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_positiveSelectedCapEscapeWithLead_three_p2mProof_a9494d31f6f0 {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ K depth meshMin columnMin fat clear : ℕ,
      0 < depth ∧ 0 < meshMin ∧ 0 < columnMin ∧ 0 < fat ∧ 0 < clear ∧
    ∀ lateGap outputHeight : ℕ, clear ≤ lateGap → a * (M : ℕ) + lateGap ≤ outputHeight →
    ∀ (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
      (capHeight height wide lead : ℕ) (upper lowerWall : Bool),
    depth ≤ capHeight → (∀ j, (meshMin : ℤ) ≤ C.upper j - C.lower j) →
    max fat (a * (M : ℕ) + lateGap) ≤ height →
    max fat (projectedOutletWindowWidth M a K lateGap) ≤ wide →
    (if upper then z + (height : ℤ) + (columnMin : ℤ) ≤ cut else cut + (columnMin : ℤ) ≤ z) →
    (if lowerWall then C.upper 1 + (fat : ℤ) ≤ q 1
      else q 1 + (wide : ℤ) + (fat : ℤ) ≤ C.lower 1) →
    z ≡ cut [ZMOD (M : ℤ)] → (M : ℕ) ∣ height → (M : ℕ) ∣ lead →
    let cap := inwardCapPrism cut capHeight (!upper) C
    let cell := capEscapeLeadCell C q cut z height wide lead upper lowerWall
    let body := Finset.univ.biUnion (fun v => (cell v).finsetCells)
    finiteRegionCharge P body = 0 ∧
    ∃ X : ExteriorReceiver P M a K lateGap (cell 3),
      X.source = cell 3 ∧ X.axis = 0 ∧ X.reflected = upper ∧ X.height = outputHeight ∧
      (∀ j : Fin 2, (cell 3).lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
        X.frame.frame.box.upper j.succ ≤ (cell 3).upper j.succ) ∧
      FiniteRegionTiling P ((cap.finsetCells ∪ body) ∪ X.output) ∧
      finiteRegionCharge P X.output = -finiteRegionCharge P cap.finsetCells := by
  obtain ⟨D, hD, relay⟩ := hP.exists_positiveInsetCapFourCellRelay_three
  refine ⟨D, hD, ?_⟩
  intro M hM hD
  obtain ⟨minimum, hMin, relay⟩ := relay M hM hD
  refine ⟨minimum, hMin, ?_⟩
  intro a ha haM
  obtain ⟨K, depth, faceWidth, oldHeight, fat, clear, hDepth, hFace, hOldHeight, hFat, hClear, _, relay⟩ :=
    relay a ha haM
  let meshMin := max fat faceWidth
  let columnMin := max fat (oldHeight + clear)
  refine ⟨K, depth, meshMin, columnMin, fat, clear, hDepth, hFace.trans_le (le_max_right _ _),
    hFat.trans_le (le_max_left _ _), hFat, hClear, ?_⟩
  intro lateGap outputHeight hGap hOut C q cut z capHeight height wide lead upper lowerWall hCap hMesh
    hHeight hWide hColumn hTurn hPhase hPeriod hLead cap cell body
  have hColFatZ : (fat : ℤ) ≤ columnMin := Int.ofNat_le.mpr (le_max_left _ _)
  have hColOldZ : ((oldHeight + clear : ℕ) : ℤ) ≤ columnMin := Int.ofNat_le.mpr (le_max_right _ _)
  have hCol : if upper then z + (height : ℤ) + fat ≤ cut else cut + (fat : ℤ) ≤ z := by
    cases upper <;> simp only [Bool.false_eq_true, if_false, if_true] at hColumn ⊢ <;> omega
  have hDir : if upper then z + (height : ℤ) ≤ cut else cut ≤ z := by
    cases upper <;> simp only [Bool.false_eq_true, if_false, if_true] at hCol ⊢ <;> omega
  let dZ := if upper then cut - (z + (height : ℤ)) else z - cut
  let columnDepth := dZ.toNat
  have hDepthZ : ((oldHeight + clear : ℕ) : ℤ) ≤ dZ := by
    push_cast at hColOldZ ⊢
    cases upper <;> simp only [dZ, Bool.false_eq_true, if_false, if_true] at hColumn ⊢ <;> omega
  have hCast : (columnDepth : ℤ) = dZ :=
    Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans hDepthZ)
  have hClock : oldHeight + clear ≤ columnDepth := by exact_mod_cast hCast ▸ hDepthZ
  let buffer := columnDepth - oldHeight
  have hBuffer : clear ≤ buffer := by dsimp only [buffer]; omega
  have hDepthEq : oldHeight + buffer = columnDepth := by dsimp only [buffer]; omega
  have hColEq : cell 0 = inwardCapPrism cut (oldHeight + buffer) upper C := by
    rw [hDepthEq]
    simp only [cell, capEscapeLeadCell, show (0 : Fin 4) ≠ 3 by decide, if_false]
    apply capEscapeInitialColumn_eq_inward
    rw [hCast]
    cases upper <;> simp only [dZ, Bool.false_eq_true, if_false, if_true] <;> omega
  have hFatC (j : Fin 2) : (fat : ℤ) ≤ C.upper j - C.lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hMesh j)
  have hSelf : C.IsNestedIn C := fun j => ⟨le_rfl,
    sub_nonneg.mp ((Int.natCast_nonneg fat).trans (hFatC j)), le_rfl⟩
  have hTurn0 : if lowerWall then C.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.lower 1 := by
    cases lowerWall <;> simp only [Bool.false_eq_true, if_false, if_true] at hTurn ⊢ <;> omega
  have hPair : Pairwise fun v w => Disjoint (cell v).cells (cell w).cells := by
    intro v w hne
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (capEscapeLeadCell_pairwise C q cut z height wide lead upper lowerWall hDir hTurn0 hne)
      (((cell v).mem_finsetCells_iff u).mpr hu) (((cell w).mem_finsetCells_iff u).mpr hv)
  obtain ⟨h01, h12, h23⟩ := capEscapeLeadCell_contacts C q cut z height wide lead fat upper lowerWall
    ((le_max_left _ _).trans hHeight) ((le_max_left _ _).trans hWide) hFatC
  have hCells := capEscapeLeadCell_fat C q cut z height wide lead fat upper lowerWall
    ((le_max_left _ _).trans hHeight) ((le_max_left _ _).trans hWide) hFatC hCol hTurn
  have hFinalDepth : ((a * (M : ℕ) + lateGap : ℕ) : ℤ) ≤ (cell 3).upper 0 - (cell 3).lower 0 := by
    change _ ≤ (capEscapeLeadTail q z height wide lead upper).upper 0 -
      (capEscapeLeadTail q z height wide lead upper).lower 0
    have he := capEscapeLeadTail_endpoints q z height wide lead upper
    rw [he.1, he.2.1]
    have hh : ((a * (M : ℕ) + lateGap : ℕ) : ℤ) ≤ height :=
      Int.ofNat_le.mpr ((le_max_right _ _).trans hHeight)
    have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
    cases upper <;> simp <;> omega
  have hFinalWidth (j : Fin 3) (hj : j ≠ 0) :
      (projectedOutletWindowWidth M a K lateGap : ℤ) ≤ (cell 3).upper j - (cell 3).lower j := by
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    change _ ≤ (capEscapeLeadTail q z height wide lead upper).upper k.succ -
      (capEscapeLeadTail q z height wide lead upper).lower k.succ
    have he := (capEscapeLeadTail_endpoints q z height wide lead upper).2.2 k
    rw [he.1, he.2, add_sub_cancel_left]
    exact Int.ofNat_le.mpr ((le_max_right _ _).trans hWide)
  obtain ⟨hAway, hCapFar, hBodyFar⟩ :=
    capEscapeLead_separation C q cut z height wide lead capHeight outputHeight upper lowerWall hDir
  obtain ⟨X, hX, hAxis, hRef, hHX, hFrame, hPositive, hCharge⟩ :=
    relay buffer lateGap outputHeight hBuffer hGap hOut C C cut capHeight upper hSelf hCap
      (fun j => (Int.ofNat_le.mpr (le_max_right _ _)).trans (hMesh j))
      cell hColEq hCells hPair h01 h12 h23 hAway hCapFar hBodyFar hFinalDepth hFinalWidth
  have hZero : finiteRegionCharge P body = 0 := hP.phaseAlignedBoxUnion_charge_zero_three M hM
    Finset.univ cell 0 cut (fun v _ => capEscapeLeadCell_normal_phases C q cut z height wide lead M upper lowerWall hPhase hPeriod hLead v)
  refine ⟨hZero, X, hX, hAxis, hRef, hHX, hFrame, hPositive, ?_⟩
  rw [finiteRegionCharge_union _ _ _ hAway.symm, hZero, add_zero] at hCharge
  exact hCharge

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveSelectedCapEscapeWithLead_three_p2mProof_a9494d31f6f0 := @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveSelectedCapEscapeWithLead_three_p2mProof_a9494d31f6f0
