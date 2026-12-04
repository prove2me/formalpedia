-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_realizedInsetCapGridRelays_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:10:10.467745+00:00
-- url     : https://prove2.me/submissions/832e9002-dd35-42f8-b03e-a2bedc03dc01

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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_a3.hex_58.Def_RectangleTilingsCapCornerReservedBand
import Definitions.hex_94.hex_29.Def_RectangleTilingsPrivateCapProducerGeometry
import Definitions.hex_4c.hex_33.Def_RectangleTilingsCapCornerEscapeChain
import Definitions.hex_92.hex_63.Def_RectangleTilingsCapCornerLeadTail
import Definitions.hex_1e.hex_d4.Def_RectangleTilingsCapEscapeEnvelope
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_13.hex_17.Def_RectangleTilingsCapCornerLeadGeometry
import Definitions.hex_89.hex_38.Def_RectangleTilingsCapFourCellRelayChart
import Definitions.hex_12.hex_cd.Def_RectangleTilingsInsetLiteralCapPartition
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_3d.hex_ef.Def_RectangleTilingsCapRelayNeighborhoods
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_35.hex_15.Def_RectangleTilingsCapCornerEscapePlacement
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_49.hex_1a.Def_RectangleTilingsInsetPhaseCapGrid
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Theorems.hex_7b.hex_3f.Thm_ContinuousRectangleTilings_exists_capCornerEscapePlacement
import Theorems.hex_39.hex_18.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveSelectedCapEscapeWithLead_three
import Theorems.hex_00.hex_8c.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_insetLiteralCapPartition_three

/-! The rounded rods use the same fixed cut sets as the endpoint-window charts. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem wallTrimmedGridCuts_mem_of_interior (lo hi phase z : ℤ) (mesh : ℕ)
    (hPhase : z ≡ phase [ZMOD (mesh : ℤ)]) (hl : (mesh : ℤ) ≤ z - lo) (hu : (mesh : ℤ) ≤ hi - z) :
    z ∈ wallTrimmedGridCuts lo hi phase mesh := by
  classical
  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ?_))
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hPhase⟩



end ContinuousRectangleTilings

/-! Exact original-column, phase and neighborhood readbacks of the
disjoint four-cell corner relay. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours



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



end ContinuousRectangleTilings

end

/-! Locate the whole corner relay in its original corner neighborhood. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open SparseDetours



theorem capEscapeEnvelope_components (C : HalfOpenLatticeBox 2) (q : Site 2) (wide : ℕ)
    (hC : ∀ j, C.lower j ≤ C.upper j) :
    C.IsNestedIn (capEscapeEnvelope C q wide) ∧
      (capEscapeWallStrip C (q 0) wide).IsNestedIn (capEscapeEnvelope C q wide) ∧
      (capEscapeTurnStrip C q wide).IsNestedIn (capEscapeEnvelope C q wide) ∧
      (square wide q).IsNestedIn (capEscapeEnvelope C q wide) := by
  have hw (j : Fin 2) : q j ≤ q j + (wide : ℤ) :=
    le_add_of_nonneg_right (Int.natCast_nonneg _)
  constructor
  · exact fun j => ⟨min_le_left _ _, hC j, le_max_left _ _⟩
  constructor
  · intro j
    fin_cases j
    · exact ⟨le_rfl, (min_le_left _ _).trans ((hC 0).trans (le_max_left _ _)), le_rfl⟩
    · exact ⟨min_le_left _ _, hC 1, le_max_left _ _⟩
  constructor
  · intro j
    fin_cases j
    · exact ⟨min_le_right _ _, hw 0, le_max_right _ _⟩
    · exact ⟨le_rfl, (min_le_left _ _).trans ((hC 1).trans (le_max_left _ _)), le_rfl⟩
  · exact fun j => ⟨min_le_right _ _, hw j, le_max_right _ _⟩

theorem capEscapeEnvelope_near {A C : HalfOpenLatticeBox 2} {q : Site 2} {wide mesh : ℕ}
    (reach : ℤ) (hr : 0 ≤ reach)
    (hCorner : ∀ j, (C.lower j = A.lower j ∨ C.upper j = A.upper j) ∧
      C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ))
    (hNear : ∀ j, |q j - C.lower j| ≤ reach) :
    NearSameCapCorner A C (capEscapeEnvelope C q wide) (reach + 3 * (mesh : ℤ) + wide) := by
  intro j
  have hs := (hCorner j).2
  have hq := abs_le.mp (hNear j)
  have hm : (0 : ℤ) ≤ mesh := Int.natCast_nonneg _
  have hw : (0 : ℤ) ≤ wide := Int.natCast_nonneg _
  push_cast at hs
  dsimp only [capEscapeEnvelope]
  split_ifs with h
  · apply max_le <;> omega
  · have he := (hCorner j).1.resolve_left h
    apply le_min <;> omega

theorem capEscape_turnGap_of_corner {A B C : HalfOpenLatticeBox 2} {q : Site 2}
    {wide mesh margin fat : ℕ}
    (hB : B.IsNestedIn A)
    (hCorner : ∀ j, (C.lower j = A.lower j ∨ C.upper j = A.upper j) ∧
      C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ))
    (hMargin : 3 * mesh + fat ≤ margin)
    (hq : ∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j) :
    if decide (C.lower 1 = A.lower 1) then C.upper 1 + (fat : ℤ) ≤ q 1
      else q 1 + (wide : ℤ) + (fat : ℤ) ≤ C.lower 1 := by
  have hc := (hCorner 1).2
  have hm : ((3 * mesh + fat : ℕ) : ℤ) ≤ margin := Int.ofNat_le.mpr hMargin
  have hb := hB 1
  have hq := hq 1
  push_cast at hc hm
  by_cases h : C.lower 1 = A.lower 1
  · simp only [h, decide_true, if_true]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    have he := (hCorner 1).1.resolve_left h
    omega

end ContinuousRectangleTilings

/-! The selected band contains the cap turn, the actual lead, and its
outgoing packet layer. Its whole square avoids the continuing rods. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes



theorem capEscapeTrimmedTurn_nested (C : HalfOpenLatticeBox 2) (q : Site 2) (wide : ℕ)
    (lowerWall : Bool) (hC : ∀ j, C.lower j ≤ C.upper j)
    (hTurn : if lowerWall then C.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.lower 1) :
    (capEscapeTrimmedTurn C q wide lowerWall).IsNestedIn (capEscapeTurnStrip C q wide) := by
  intro j
  fin_cases j
  · exact ⟨le_rfl, le_add_of_nonneg_right (Int.natCast_nonneg _), le_rfl⟩
  · cases lowerWall
    · simp only [capEscapeTrimmedTurn, capEscapeTurnStrip, Matrix.cons_val_zero, Matrix.cons_val_one,
        Bool.false_eq_true, if_false] at hTurn ⊢
      exact ⟨(min_le_right _ _).trans (le_add_of_nonneg_right (Int.natCast_nonneg _)), hTurn,
        (hC 1).trans (le_max_left _ _)⟩
    · simp only [capEscapeTrimmedTurn, capEscapeTurnStrip, Matrix.cons_val_zero, Matrix.cons_val_one, if_true] at hTurn ⊢
      exact ⟨(min_le_left _ _).trans (hC 1), hTurn,
        (le_add_of_nonneg_right (Int.natCast_nonneg _)).trans (le_max_right _ _)⟩

theorem tailPrismBox_endpoint_mono {C D : HalfOpenLatticeBox 2} {z start : ℤ} {height total : ℕ}
    (hC : C.IsNestedIn D) (hStart : start ≤ z) (hEnd : z + (height : ℤ) ≤ start + (total : ℤ)) :
    ∀ j, (tailPrismBox start total D).lower j ≤ (tailPrismBox z height C).lower j ∧
      (tailPrismBox z height C).upper j ≤ (tailPrismBox start total D).upper j := by
  intro j
  exact Fin.cases (⟨hStart, hEnd⟩) (fun k => ⟨(hC k).1, (hC k).2.2⟩) j

theorem capEscapeInitialColumn_is_prism (C : HalfOpenLatticeBox 2) (cut z : ℤ)
    (height : ℕ) (upper : Bool)
    (hDir : if upper then z + (height : ℤ) ≤ cut else cut ≤ z) :
    ∃ start depth, capEscapeInitialColumn C cut z height upper = tailPrismBox start depth C := by
  let l := if upper then z + (height : ℤ) else cut
  let u := if upper then cut else z
  have hd : 0 ≤ u - l := by cases upper <;> simp [l, u] at hDir ⊢ <;> omega
  have he := Int.toNat_of_nonneg hd
  refine ⟨l, (u-l).toNat, ?_⟩
  apply HalfOpenLatticeBox.ext
  · rfl
  · funext j
    refine Fin.cases ?_ (fun _ => rfl) j
    change u = l + (↑(u-l).toNat : ℤ)
    omega

theorem capEscapeLeadTail_farLayer_in_band (q : Site 2) (band : ℤ)
    (height wide lead outputHeight : ℕ) (upper : Bool) :
    let z := capEscapeTurnStart band lead outputHeight upper
    let last := capEscapeLeadTail q z height wide lead upper
    let capBand := tailPrismBox band (height + lead + outputHeight) (square wide q)
    (∀ j, capBand.lower j ≤ last.lower j ∧ last.upper j ≤ capBand.upper j) ∧
    (∀ j, capBand.lower j ≤ (last.farLayerBox 0 upper outputHeight).lower j ∧
      (last.farLayerBox 0 upper outputHeight).upper j ≤ capBand.upper j) := by
  intro z last capBand
  have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
  have ho : (0 : ℤ) ≤ outputHeight := Int.natCast_nonneg _
  constructor <;> intro j <;> refine Fin.cases ?_ (fun k => ?_) j
  · cases upper <;> simp [z, last, capBand, capEscapeTurnStart, capEscapeLeadTail, tailPrismBox, Nat.cast_add] <;> omega
  · exact ⟨le_rfl, le_rfl⟩
  · cases upper <;> simp [z, last, capBand, capEscapeTurnStart, capEscapeLeadTail, HalfOpenLatticeBox.farLayerBox,
      HalfOpenLatticeBox.axisSlab, tailPrismBox, Nat.cast_add] <;> omega
  · simp [HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, Ne.symm (Fin.succ_ne_zero k)]
    exact ⟨le_rfl, le_rfl⟩

end ContinuousRectangleTilings

/-! A single choice of the phased band protects both the cap relay and
the outgoing physical packet layer from the continuing catalogue. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes

theorem exists_selectedCapCornerReservedBand {ι : Type} (I : Finset ι)
    (R : ι → HalfOpenLatticeBox 3) (own : ι → Fin 3)
    (A : HalfOpenLatticeBox 3) (B C : HalfOpenLatticeBox 2)
    (M period : ℕ+) (mesh rodBound N height wide lead outputHeight earlyGap lateGap margin coreBound fat columnMin : ℕ)
    (cut start finish : ℤ) (upper : Bool)
    (hCount : I.card ≤ N) (hHeight : (M : ℕ) ∣ height) (hLead : (M : ℕ) ∣ lead)
    (hOutputHeight : (M : ℕ) ∣ outputHeight)
    (hOrder : ∀ r ∈ I, (R r).lower 0 ≤ (R r).upper 0)
    (hRod : ∀ r ∈ I, ∀ j ≠ own r, (R r).upper j - (R r).lower j ≤ (rodBound : ℤ))
    (hCorner : ∀ j : Fin 2, (C.lower j = A.lower j.succ ∨ C.upper j = A.upper j.succ) ∧
      C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ))
    (hGuard : ∀ r ∈ I, ∀ j ≠ own r,
      A.lower j + ((3 * mesh + earlyGap : ℕ) : ℤ) ≤ (R r).lower j ∧
        (R r).upper j + ((3 * mesh + earlyGap : ℕ) : ℤ) ≤ A.upper j)
    (hB : B.IsNestedIn (RodPrivateColumns.transverse A)) (hC : C.IsNestedIn (RodPrivateColumns.transverse A))
    (hBasePhase : ∀ j, B.upper j ≡ B.lower j [ZMOD (period : ℤ)])
    (hWideDiv : (period : ℕ) ∣ wide) (hMarginDiv : (period : ℕ) ∣ margin)
    (hCoreBound : ∀ j, B.lower j - A.lower j.succ ≤ (coreBound : ℤ) ∧
      A.upper j.succ - B.upper j ≤ (coreBound : ℤ))
    (hBRoom : ∀ j, 2 * reach N period rodBound wide lateGap +
      (wide : ℤ) + 2 * (margin : ℤ) ≤ B.upper j - B.lower j)
    (hEarlyLate : earlyGap ≤ lateGap) (hMargin : 3 * mesh + fat ≤ margin)
    (hStartPhase : start ≡ cut [ZMOD (M : ℤ)])
    (hColumn : if upper then finish + (columnMin : ℤ) ≤ cut else cut + (columnMin : ℤ) ≤ start) :
    let total := height + lead + outputHeight
    let lowerWall := decide (C.lower 1 = A.lower 2)
    ((((I.card + 1) * ((total + rodBound + 2 * lateGap + 1) * (M : ℕ)) : ℕ)) : ℤ) ≤ finish - start →
    ∃ (band : ℤ) (q : Site 2),
      let z := capEscapeTurnStart band lead outputHeight upper
      let cell := capEscapeLeadCell C q cut z height wide lead upper lowerWall
      start ≤ band ∧ band + (total : ℤ) ≤ finish ∧ z ≡ cut [ZMOD (M : ℤ)] ∧
      (if upper then z + (height : ℤ) + (columnMin : ℤ) ≤ cut else cut + (columnMin : ℤ) ≤ z) ∧
      (if lowerWall then C.upper 1 + (fat : ℤ) ≤ q 1 else q 1 + (wide : ℤ) + (fat : ℤ) ≤ C.lower 1) ∧
      (∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j ∧
        q j ≡ B.lower j + (margin : ℤ) [ZMOD (period : ℤ)]) ∧
      (square wide q).IsNestedIn B ∧
      NearSameCapCorner (RodPrivateColumns.transverse A) C (capEscapeEnvelope C q wide)
        (reach N period rodBound wide lateGap + ((coreBound + 3 * mesh + wide + margin : ℕ) : ℤ) +
          3 * (mesh : ℤ) + wide) ∧
      (∀ r ∈ I, (cell 0).SeparatedBy (R r) (earlyGap : ℤ) ∧ (cell 1).SeparatedBy (R r) (earlyGap : ℤ) ∧
        (cell 2).SeparatedBy (R r) (lateGap : ℤ) ∧ (cell 3).SeparatedBy (R r) (lateGap : ℤ) ∧
        ((cell 3).farLayerBox 0 upper outputHeight).SeparatedBy (R r) (lateGap : ℤ)) := by
  intro total lowerWall hRoom
  have hPeriod : (M : ℕ) ∣ total := dvd_add (dvd_add hHeight hLead) hOutputHeight
  obtain ⟨band, q, hBand, hEnd, hPhase, _, hQ, hInside, _, _, hAwayColumn, hAwayWall, hAwayTurn, hAwayWide⟩ :=
    exists_capCornerEscapePlacement I R own A B C M period mesh rodBound N wide total earlyGap lateGap margin coreBound
      start finish hCount hPeriod hOrder hRod hCorner hGuard hB hC hBasePhase hWideDiv hMarginDiv hCoreBound
      hBRoom hRoom hEarlyLate
  let z := capEscapeTurnStart band lead outputHeight upper
  let cell := capEscapeLeadCell C q cut z height wide lead upper lowerWall
  have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
  have ho : (0 : ℤ) ≤ outputHeight := Int.natCast_nonneg _
  have hNearTurn : band ≤ z ∧ z + (height : ℤ) ≤ band + (total : ℤ) := by
    cases upper <;> simp [z, capEscapeTurnStart, total, Nat.cast_add] <;> omega
  have hPhaseBase := hPhase.trans hStartPhase
  have hLeadMod : (lead : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hLead)
  have hOutputMod : (outputHeight : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hOutputHeight)
  have hZPhase : z ≡ cut [ZMOD (M : ℤ)] := by
    cases upper
    · exact hPhaseBase
    · simpa [z, capEscapeTurnStart] using (hPhaseBase.add hLeadMod).add hOutputMod
  have hCol : if upper then z + (height : ℤ) + (columnMin : ℤ) ≤ cut else cut + (columnMin : ℤ) ≤ z := by
    cases upper <;> simp at hColumn ⊢ <;> omega
  have hDir : if upper then z + (height : ℤ) ≤ cut else cut ≤ z := by
    have hNonneg : (0 : ℤ) ≤ columnMin := Int.natCast_nonneg _
    cases upper <;> simp at hCol ⊢ <;> omega
  have hTurn : if lowerWall then C.upper 1 + (fat : ℤ) ≤ q 1 else q 1 + (wide : ℤ) + (fat : ℤ) ≤ C.lower 1 :=
    capEscape_turnGap_of_corner hB hCorner hMargin (fun j => ⟨(hQ j).1, (hQ j).2.1⟩)
  have hTurn0 : if lowerWall then C.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.lower 1 := by
    have h : (0 : ℤ) ≤ fat := Int.natCast_nonneg _
    by_cases hLower : C.lower 1 = A.lower 2 <;> simp [lowerWall, hLower] at hTurn ⊢ <;> omega
  refine ⟨band, q, hBand, hEnd, hZPhase, hCol, hTurn,
    fun j => ⟨(hQ j).1, (hQ j).2.1, (hQ j).2.2.1⟩, hInside, ?_, ?_⟩
  · apply capEscapeEnvelope_near _ ?_ hCorner (fun j => (hQ j).2.2.2)
    exact add_nonneg (reach_nonneg N period rodBound wide lateGap period.pos) (Int.natCast_nonneg _)
  · intro r hr
    obtain ⟨colStart, colDepth, hColumnBox⟩ := capEscapeInitialColumn_is_prism C cut z height upper hDir
    have hw := (hAwayWall r hr).mono_endpoints
      (tailPrismBox_endpoint_mono (C := capEscapeWallStrip C (q 0) wide) (D := capEscapeWallStrip C (q 0) wide)
        (fun j => ⟨le_rfl, ((capEscapeEnvelope_components C q wide (fun k => (hC k).2.1)).2.1 j).2.1, le_rfl⟩)
        hNearTurn.1 hNearTurn.2)
    have ht := (hAwayTurn r hr).mono_endpoints
      (tailPrismBox_endpoint_mono (capEscapeTrimmedTurn_nested C q wide lowerWall
        (fun j => (hC j).2.1) hTurn0) hNearTurn.1 hNearTurn.2)
    obtain ⟨hLast, hFar⟩ := capEscapeLeadTail_farLayer_in_band q band height wide lead outputHeight upper
    refine ⟨?_, hw, ht, (hAwayWide r hr).mono_endpoints hLast, (hAwayWide r hr).mono_endpoints hFar⟩
    change (capEscapeInitialColumn C cut z height upper).SeparatedBy (R r) (earlyGap : ℤ)
    rw [hColumnBox]
    exact hAwayColumn r hr colStart colDepth

end ContinuousRectangleTilings

end

/-! The original cap, all relay components and its outgoing layer have
literal lateral endpoints on the same fine grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes



theorem capEscapeLead_lateral_contained (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead outputHeight : ℕ) (upper lowerWall : Bool)
    (hC : ∀ j, C.lower j ≤ C.upper j)
    (hTurn : if lowerWall then C.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.lower 1) :
    let cell := capEscapeLeadCell C q cut z height wide lead upper lowerWall
    let envelope := capEscapeEnvelope C q wide
    (∀ v, (tailLatticeBox (cell v)).IsNestedIn envelope) ∧
    (tailLatticeBox ((cell 3).farLayerBox 0 upper outputHeight)).IsNestedIn envelope := by
  intro cell envelope
  obtain ⟨hC', hWall, hStrip, hWide⟩ := capEscapeEnvelope_components C q wide hC
  have hTrim := capEscapeTrimmedTurn_nested C q wide lowerWall hC hTurn
  have hTurn' : (capEscapeTrimmedTurn C q wide lowerWall).IsNestedIn envelope := fun j =>
    ⟨(hStrip j).1.trans (hTrim j).1, (hTrim j).2.1, (hTrim j).2.2.trans (hStrip j).2.2⟩
  constructor
  · intro v
    fin_cases v
    · exact hC'
    · exact hWall
    · exact hTurn'
    · exact hWide
  · have hFar : tailLatticeBox ((cell 3).farLayerBox 0 upper outputHeight) = tailLatticeBox (cell 3) := by
      apply HalfOpenLatticeBox.ext <;> funext j <;> cases upper <;>
        simp [HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, tailLatticeBox]
    rw [hFar]
    exact hWide

theorem capEscapeLead_lateral_grid (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) (levels : Fin 2 → Finset ℤ)
    (hC : ∀ j, C.lower j ∈ levels j ∧ C.upper j ∈ levels j)
    (hq : ∀ j, q j ∈ levels j ∧ q j + (wide : ℤ) ∈ levels j) :
    ∀ v j, (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).lower j.succ ∈ levels j ∧
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).upper j.succ ∈ levels j := by
  intro v j
  change (tailLatticeBox (capEscapeLeadCell C q cut z height wide lead upper lowerWall v)).lower j ∈ levels j ∧
    (tailLatticeBox (capEscapeLeadCell C q cut z height wide lead upper lowerWall v)).upper j ∈ levels j
  fin_cases v
  · exact hC j
  · fin_cases j
    · change min (C.lower 0) (q 0) ∈ levels 0 ∧ max (C.upper 0) (q 0 + wide) ∈ levels 0
      constructor
      · rw [min_def]
        split_ifs
        · exact (hC 0).1
        · exact (hq 0).1
      · rw [max_def]
        split_ifs
        · exact (hq 0).2
        · exact (hC 0).2
    · exact hC 1
  · fin_cases j
    · exact hq 0
    · cases lowerWall
      · exact ⟨(hq 1).2, (hC 1).1⟩
      · exact ⟨(hC 1).2, (hq 1).1⟩
  · exact hq j

end ContinuousRectangleTilings

end

/-! An actual phase cap is partitioned before any late escape is selected.
Each uncovered corner then receives an inward phased, positive export. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours

theorem TwoAxisCondition.exists_realizedInsetCapGridRelays_three_p2mProof_9a1ef644e842 {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ K depth meshMin columnMin fat clear : ℕ,
      0 < depth ∧ 0 < meshMin ∧ 0 < columnMin ∧ 0 < fat ∧ 0 < clear ∧
    ∀ {ι ν : Type} (I : Finset ι) (R : ι → HalfOpenLatticeBox 3)
      (J : Finset ν) (F : ν → HalfOpenLatticeBox 3) (own : ν → Fin 3)
      (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2)
      (phase : Site 2) (mesh : ℕ+) (rodBound N height wide lead outputHeight earlyGap lateGap geometryGap margin : ℕ)
      (cut start finish : ℤ) (capHeight : ℕ) (upper : Bool),
    let U := tailLatticeBox A
    let cap := inwardCapPrism cut capHeight (!upper) U
    let total := height + lead + outputHeight
    let cornerReach := reach N mesh rodBound wide geometryGap + ((2 * (mesh : ℕ) + 3 * (mesh : ℕ) + wide + margin : ℕ) : ℤ) +
      3 * (mesh : ℤ) + wide
    (capHeight = 0 ∨ depth ≤ capHeight) → meshMin ≤ (mesh : ℕ) → (M : ℕ) ∣ (mesh : ℕ) →
    (∀ j, (mesh : ℤ) ≤ B.lower j - U.lower j ∧ (mesh : ℤ) ≤ U.upper j - B.upper j) →
    (∀ j, B.lower j - U.lower j < ((2 * (mesh : ℕ) : ℕ) : ℤ) ∧
      U.upper j - B.upper j < ((2 * (mesh : ℕ) : ℕ) : ℤ)) →
    (∀ j, B.lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ B.upper j ≡ phase j [ZMOD (mesh : ℤ)]) →
    (∀ j, ((2 * (mesh : ℕ) : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
    (∀ i ∈ I, ((R i).upper 0 ≤ cap.lower 0 ∨ cap.upper 0 ≤ (R i).lower 0) ∨
      (R i).lower 0 ≤ cap.lower 0 ∧ cap.upper 0 ≤ (R i).upper 0) →
    (∀ i ∈ I, (R i).lower 0 ≤ cap.lower 0 → cap.upper 0 ≤ (R i).upper 0 →
      ∀ j, (tailLatticeBox (R i)).lower j ∈ insetPhaseCapCuts U B phase mesh j ∧
        (tailLatticeBox (R i)).upper j ∈ insetPhaseCapCuts U B phase mesh j) →
    (∀ r ∈ J, (F r).lower 0 ≤ (F r).upper 0) →
    (∀ r ∈ J, ∀ j ≠ own r, (F r).upper j - (F r).lower j ≤ (rodBound : ℤ)) →
    (∀ r ∈ J, ∀ j ≠ own r, A.lower j + ((3 * (mesh : ℕ) + earlyGap : ℕ) : ℤ) ≤ (F r).lower j ∧
      (F r).upper j + ((3 * (mesh : ℕ) + earlyGap : ℕ) : ℤ) ≤ A.upper j) →
    J.card ≤ N → (M : ℕ) ∣ height → (M : ℕ) ∣ lead → (M : ℕ) ∣ outputHeight →
    (mesh : ℕ) ∣ wide → (mesh : ℕ) ∣ margin →
    clear ≤ lateGap → a * (M : ℕ) + lateGap ≤ outputHeight →
    max fat (a * (M : ℕ) + lateGap) ≤ height →
    max fat (projectedOutletWindowWidth M a K lateGap) ≤ wide →
    (∀ j, 2 * reach N mesh rodBound wide geometryGap + (wide : ℤ) + 2 * (margin : ℤ) ≤ B.upper j - B.lower j) →
    earlyGap ≤ geometryGap → 3 * (mesh : ℕ) + fat ≤ margin →
    start ≡ cut [ZMOD (M : ℤ)] →
    (if upper then finish + (columnMin : ℤ) ≤ cut else cut + (columnMin : ℤ) ≤ start) →
    ((((J.card + 1) * ((total + rodBound + 2 * geometryGap + 1) * (M : ℕ)) : ℕ)) : ℤ) ≤ finish - start →
    ∃ S : InsetLiteralCapPartition P U B I R phase mesh cut capHeight upper,
      ∀ C : ↥S.corners, ∃ (band : ℤ) (q : Site 2),
        let z := capEscapeTurnStart band lead outputHeight upper
        let lowerWall := decide (C.val.lower 1 = A.lower 2)
        let cell := capEscapeLeadCell C.val q cut z height wide lead upper lowerWall
        let body := Finset.univ.biUnion (fun v => (cell v).finsetCells)
        let envelope := capEscapeEnvelope C.val q wide
        start ≤ band ∧ band + (total : ℤ) ≤ finish ∧
        (∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j) ∧
        (if lowerWall then C.val.upper 1 + (fat : ℤ) ≤ q 1
          else q 1 + (wide : ℤ) + (fat : ℤ) ≤ C.val.lower 1) ∧
        (square wide q).IsNestedIn B ∧ NearSameCapCorner U C.val envelope cornerReach ∧
        (∀ v, (tailLatticeBox (cell v)).IsNestedIn envelope) ∧
        (tailLatticeBox ((cell 3).farLayerBox 0 upper outputHeight)).IsNestedIn envelope ∧
        (∀ v j, (cell v).lower j.succ ∈ wallTrimmedGridCuts (U.lower j) (U.upper j) (phase j) mesh ∧
          (cell v).upper j.succ ∈ wallTrimmedGridCuts (U.lower j) (U.upper j) (phase j) mesh) ∧
        (∀ v, (cell v).lower 0 ≡ cut [ZMOD (M : ℤ)] ∧ (cell v).upper 0 ≡ cut [ZMOD (M : ℤ)]) ∧
        finiteRegionCharge P body = 0 ∧
        (∀ r ∈ J, (cell 0).SeparatedBy (F r) (earlyGap : ℤ) ∧ (cell 1).SeparatedBy (F r) (earlyGap : ℤ) ∧
          (cell 2).SeparatedBy (F r) (geometryGap : ℤ) ∧ (cell 3).SeparatedBy (F r) (geometryGap : ℤ) ∧
          ((cell 3).farLayerBox 0 upper outputHeight).SeparatedBy (F r) (geometryGap : ℤ)) ∧
        ∃ X : ExteriorReceiver P M a K lateGap (cell 3),
          X.source = cell 3 ∧ X.axis = 0 ∧ X.reflected = upper ∧ X.height = outputHeight ∧
          (∀ j : Fin 2, (cell 3).lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
            X.frame.frame.box.upper j.succ ≤ (cell 3).upper j.succ) ∧
          FiniteRegionTiling P (((inwardCapPrism cut capHeight (!upper) C.val).finsetCells ∪ body) ∪ X.output) ∧
          finiteRegionCharge P X.output = -finiteRegionCharge P (inwardCapPrism cut capHeight (!upper) C.val).finsetCells := by
  obtain ⟨D, hD, positive⟩ := hP.exists_positiveSelectedCapEscapeWithLead_three
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  obtain ⟨minimum, hMin, positive⟩ := positive M hM hDM
  obtain ⟨gridMin, grid⟩ := hP.exists_insetLiteralCapPartition_three M hM
  refine ⟨minimum, hMin, ?_⟩
  intro a ha haM
  obtain ⟨K, depth, faceMin, columnMin, fat, clear, hDepth, hFaceMin, hColumnMin, hFat, hClear, positive⟩ :=
    positive a ha haM
  refine ⟨K, max gridMin depth, max gridMin faceMin, columnMin, fat, clear,
    hDepth.trans_le (le_max_right _ _), hFaceMin.trans_le (le_max_right _ _), hColumnMin, hFat, hClear, ?_⟩
  intro ι ν I R J F own A B phase mesh rodBound N height wide lead outputHeight earlyGap lateGap geometryGap margin
    cut start finish capHeight upper U cap total cornerReach hCap hMesh hMeshPeriod
    hInset hCore hPhase hSpan hShape hReserve hOrder hRod hGuard hCount hHeight hLead hOutputHeight
    hWideDiv hMarginDiv hClearLate hOut hHL hWL hBRoom hEarlyLate hMargin hStartPhase hColumn hBandRoom
  rcases hCap with hZero | hCap
  · subst capHeight
    refine ⟨InsetLiteralCapPartition.empty P U B I R phase mesh cut upper, ?_⟩
    intro C
    exact (Finset.notMem_empty C.val C.property).elim
  obtain ⟨S⟩ := grid U B I R phase mesh mesh.pos ((le_max_left _ _).trans hMesh) hMeshPeriod
    hInset hCore hPhase hSpan cut capHeight upper (Or.inr ((le_max_left _ _).trans hCap)) hShape hReserve
  refine ⟨S, ?_⟩
  intro C
  obtain ⟨hGrid, hCorner, hC⟩ := S.corner_data C.val C.property
  have hB : B.IsNestedIn U := by
    intro j
    have hh := hInset j
    have hw := hSpan j
    have hm : (0 : ℤ) ≤ mesh := Int.natCast_nonneg _
    push_cast at hw
    exact ⟨by omega, by omega, by omega⟩
  have hCore' (j : Fin 2) : B.lower j - A.lower j.succ ≤ ((2 * (mesh : ℕ) : ℕ) : ℤ) ∧
      A.upper j.succ - B.upper j ≤ ((2 * (mesh : ℕ) : ℕ) : ℤ) := ⟨(hCore j).1.le, (hCore j).2.le⟩
  obtain ⟨band, q, hBand, hEnd, hZPhase, hCol, hTurn, hQ, hInside, hNear, hAvoid⟩ :=
    exists_selectedCapCornerReservedBand J F own A B C.val M mesh mesh rodBound N height wide lead outputHeight
      earlyGap geometryGap margin (2 * (mesh : ℕ)) fat columnMin cut start finish upper hCount hHeight hLead hOutputHeight
      hOrder hRod (fun j => ⟨(hCorner j).1, (hCorner j).2.2⟩) hGuard hB hC
      (fun j => (hPhase j).2.trans (hPhase j).1.symm) hWideDiv hMarginDiv hCore' hBRoom hEarlyLate hMargin
      hStartPhase hColumn hBandRoom
  let z := capEscapeTurnStart band lead outputHeight upper
  let lowerWall := decide (C.val.lower 1 = A.lower 2)
  have hTurn' : if lowerWall then C.val.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.val.lower 1 := by
    have h : (0 : ℤ) ≤ fat := Int.natCast_nonneg _
    change (if lowerWall then C.val.upper 1 + (fat : ℤ) ≤ q 1
      else q 1 + (wide : ℤ) + (fat : ℤ) ≤ C.val.lower 1) at hTurn
    by_cases hc : C.val.lower 1 = A.lower 2 <;> simp [lowerWall, hc] at hTurn ⊢ <;> omega
  obtain ⟨hCell, hFar⟩ := capEscapeLead_lateral_contained C.val q cut z height wide lead outputHeight upper lowerWall
    (fun j => (hC j).2.1) hTurn'
  have hQPhase (j : Fin 2) : q j ≡ phase j [ZMOD (mesh : ℤ)] ∧
      q j + (wide : ℤ) ≡ phase j [ZMOD (mesh : ℤ)] := by
    have hM : (margin : ℤ) ≡ 0 [ZMOD (mesh : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hMarginDiv)
    have hW : (wide : ℤ) ≡ 0 [ZMOD (mesh : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hWideDiv)
    have h0 : q j ≡ phase j [ZMOD (mesh : ℤ)] := (hQ j).2.2.trans
      (by simpa only [add_zero] using (hPhase j).1.add hM)
    exact ⟨h0, by simpa only [add_zero] using h0.add hW⟩
  have hQCut (j : Fin 2) : q j ∈ wallTrimmedGridCuts (U.lower j) (U.upper j) (phase j) mesh ∧
      q j + (wide : ℤ) ∈ wallTrimmedGridCuts (U.lower j) (U.upper j) (phase j) mesh := by
    have hh := hInset j
    have hq := (hQ j).1
    have hu := (hQ j).2.1
    have hm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
    have hw : (0 : ℤ) ≤ wide := Int.natCast_nonneg _
    constructor <;> apply wallTrimmedGridCuts_mem_of_interior <;> first
      | exact (hQPhase j).1
      | exact (hQPhase j).2
      | omega
  have hGrid' := capEscapeLead_lateral_grid C.val q cut z height wide lead upper lowerWall
    (fun j => wallTrimmedGridCuts (U.lower j) (U.upper j) (phase j) mesh)
    (fun j => ⟨(Finset.mem_filter.mp (hGrid j).1).1, (Finset.mem_filter.mp (hGrid j).2.1).1⟩) hQCut
  obtain ⟨hBodyCharge, hPositive⟩ :=
    positive lateGap outputHeight hClearLate hOut C.val q cut z capHeight height wide lead upper lowerWall
      ((le_max_right _ _).trans hCap)
      (fun j => (Int.ofNat_le.mpr ((le_max_right _ _).trans hMesh)).trans (hCorner j).2.1)
      hHL hWL hCol hTurn hZPhase hHeight hLead
  refine ⟨band, q, hBand, hEnd, (fun j => ⟨(hQ j).1, (hQ j).2.1⟩), hTurn, hInside, hNear,
    hCell, hFar, hGrid', ?_, hBodyCharge, hAvoid, hPositive⟩
  exact capEscapeLeadCell_normal_phases C.val q cut z height wide lead M upper lowerWall hZPhase hHeight hLead

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_realizedInsetCapGridRelays_three_p2mProof_9a1ef644e842 := @ContinuousRectangleTilings.TwoAxisCondition.exists_realizedInsetCapGridRelays_three_p2mProof_9a1ef644e842
