-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.close_wholeNativePhaseCapSpine_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:35:11.093479+00:00
-- url     : https://prove2.me/submissions/9175f449-aa7c-42e5-b93f-8e1f9aed89ad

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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-! Exact projected charge of a wrapper containing both processor caps. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



theorem phaseCaps_partition (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ)
    (hL : B.lower i ≤ lo) (hM : lo ≤ hi) (hU : hi ≤ B.upper i) :
    let C := (B.axisSlab i lo hi).finsetCells
    Disjoint (phaseCapCells B i lo hi) C ∧ phaseCapCells B i lo hi ∪ C = B.finsetCells := by
  intro C
  have hLeft := B.axisSlab_finsetCells_disjoint i (B.lower i) lo hi
  have hRight := (B.axisSlab_finsetCells_disjoint i lo hi (B.upper i)).symm
  constructor
  · exact Finset.disjoint_union_left.mpr ⟨hLeft, hRight⟩
  · unfold phaseCapCells
    rw [Finset.union_right_comm]
    change ((B.axisSlab i (B.lower i) lo).finsetCells ∪ (B.axisSlab i lo hi).finsetCells) ∪
      (B.axisSlab i hi (B.upper i)).finsetCells = B.finsetCells
    rw [B.axisSlab_finsetCells_split i (B.lower i) lo hi hL hM,
      B.axisSlab_finsetCells_split i (B.lower i) hi (B.upper i) (hL.trans hM) hU,
      HalfOpenLatticeBox.axisSlab_eq_self]

/-- A period-long middle contributes zero projected charge. The whole
charge of an arbitrary-residue base therefore belongs to its two caps. -/
theorem TwoAxisCondition.phaseCaps_charge_eq_base_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (M : ℕ) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ) (hB : ∀ j, B.lower j ≤ B.upper j)
    (hL : B.lower i ≤ lo) (hMid : lo ≤ hi) (hU : hi ≤ B.upper i)
    (hPeriod : (M : ℤ) ∣ hi - lo) :
    finiteRegionCharge Q (phaseCapCells B i lo hi) = finiteRegionCharge Q B.finsetCells := by
  let C := B.axisSlab i lo hi
  have hMidOrder (j : Fin 3) : C.lower j ≤ C.upper j := by
    by_cases hj : j = i
    · subst j
      simpa [C, HalfOpenLatticeBox.axisSlab] using hMid
    · simpa [C, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hB j
  have hDvd : (M : ℤ) ∣ C.upper i - C.lower i := by simpa [C, HalfOpenLatticeBox.axisSlab] using hPeriod
  have hZero := hQ.finiteRegionCharge_periodicSide_three M hM C hMidOrder i hDvd
  obtain ⟨hDis, hUnion⟩ := phaseCaps_partition B i lo hi hL hMid hU
  rw [← hUnion, finiteRegionCharge_union _ _ _ hDis, hZero, add_zero]

/-- Cap charge and physical charge cancel even when the physical footprint
union is charged. The original physical holes are removed as whole sets.
Any part of a straight carrier in a cap is neutral by its transverse period. -/
theorem TwoAxisCondition.phaseCapWrapper_residual_charge_zero_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (M : ℕ) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ) (hB : ∀ j, B.lower j ≤ B.upper j)
    (hL : B.lower i ≤ lo) (hMid : lo ≤ hi) (hU : hi ≤ B.upper i)
    (hPeriod : (M : ℤ) ∣ hi - lo)
    (middle physical foreign : Finset (Site 3))
    (hMiddle : middle ⊆ (B.axisSlab i lo hi).finsetCells)
    (hMiddleZero : finiteRegionCharge Q middle = 0)
    (hPhysical : physical ⊆ B.finsetCells)
    (hPhysicalZero : finiteRegionCharge Q (B.finsetCells \ physical) = 0)
    (hReserve : physical ∪ foreign ⊆ phaseCapCells B i lo hi ∪ middle)
    (hForeign : Disjoint physical foreign)
    (hForeignZero : finiteRegionCharge Q foreign = 0) :
    finiteRegionCharge Q ((phaseCapCells B i lo hi ∪ middle) \ (physical ∪ foreign)) = 0 := by
  have hCap := hQ.phaseCaps_charge_eq_base_three M hM B i lo hi hB hL hMid hU hPeriod
  have hDis := (phaseCaps_partition B i lo hi hL hMid hU).1.mono_right hMiddle
  have hH : finiteRegionCharge Q B.finsetCells = finiteRegionCharge Q physical := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hPhysical] at hPhysicalZero
    exact sub_eq_zero.mp hPhysicalZero
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hReserve,
    finiteRegionCharge_union _ _ _ hDis, finiteRegionCharge_union _ _ _ hForeign, hMiddleZero, hForeignZero,
    add_zero, add_zero, hCap, hH, sub_self]

end ContinuousRectangleTilings

end

/-! Exact raw physical punctures under enclosure and wrapper attachment. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem protected_enclosure_partition {d : ℕ} {ι : Type*}
    (B W : Finset (Site d)) (I : Finset ι) (E R : ι → Finset (Site d))
    (hES : ∀ r ∈ I, E r ⊆ B \ W) (hRE : ∀ r ∈ I, R r ⊆ E r)
    (hPair : (I : Set ι).PairwiseDisjoint E) :
    (B \ (W ∪ I.biUnion E)) ∪ (I.biUnion fun r => E r \ R r) = B \ (W ∪ I.biUnion R) := by
  classical
  ext u
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨huB, hNo⟩ := Finset.mem_sdiff.mp h
      refine Finset.mem_sdiff.mpr ⟨huB, ?_⟩
      intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact hNo (Finset.mem_union_left _ hu)
      · obtain ⟨r, hr, hu⟩ := Finset.mem_biUnion.mp hu
        exact hNo (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, hRE r hr hu⟩))
    · obtain ⟨r, hr, huRegion⟩ := Finset.mem_biUnion.mp h
      obtain ⟨huE, huR⟩ := Finset.mem_sdiff.mp huRegion
      have huBW := Finset.mem_sdiff.mp (hES r hr huE)
      refine Finset.mem_sdiff.mpr ⟨huBW.1, ?_⟩
      intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact huBW.2 hu
      · obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hu
        by_cases he : r = t
        · subst t
          exact huR hut
        · exact Finset.disjoint_left.mp (hPair hr ht he) huE (hRE t ht hut)
  · intro h
    obtain ⟨huB, hNo⟩ := Finset.mem_sdiff.mp h
    by_cases he : u ∈ I.biUnion E
    · obtain ⟨r, hr, huE⟩ := Finset.mem_biUnion.mp he
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_sdiff.mpr
        ⟨huE, fun huR => hNo (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, huR⟩))⟩⟩
    · apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr ⟨huB, fun hu => (Finset.mem_union.mp hu).elim
        (fun huW => hNo (Finset.mem_union_left _ huW)) he⟩







end ContinuousRectangleTilings

end

/-! Join early positive native pieces and late positive packet-avoiding bulk. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

/-- Each native piece positively fills its local complement together
with its literal outgoing packet. The bulk avoids exactly those
packets. Its neutrality follows from the full physical charge equation,
without requiring any individual native charge to vanish. -/
theorem FiniteRegionTiling.close_nativePacketBulk {d : ℕ} {P : Finset (Box d)} {κ : Type*}
    (I : Finset κ) (B reserved : Finset (Site d))
    (node old output : κ → Finset (Site d))
    (hNodeInside : ∀ i ∈ I, node i ⊆ B \ reserved)
    (hOld : ∀ i ∈ I, old i ⊆ node i)
    (hNodePair : (I : Set κ).PairwiseDisjoint node)
    (hOutput : ∀ i ∈ I, output i ⊆ B \ (reserved ∪ I.biUnion node))
    (hOutputPair : (I : Set κ).PairwiseDisjoint output)
    (hNative : ∀ i ∈ I, FiniteRegionTiling P ((node i \ old i) ∪ output i))
    (hBulk : finiteRegionCharge P ((B \ (reserved ∪ I.biUnion node)) \ I.biUnion output) = 0 →
      FiniteRegionTiling P ((B \ (reserved ∪ I.biUnion node)) \ I.biUnion output))
    (hWhole : finiteRegionCharge P (B \ (reserved ∪ I.biUnion old)) = 0) :
    FiniteRegionTiling P (B \ (reserved ∪ I.biUnion old)) := by
  classical
  let exterior := B \ (reserved ∪ I.biUnion node)
  let outputs := I.biUnion output
  let native := I.biUnion fun i => (node i \ old i) ∪ output i
  let pieces := I.biUnion fun i => node i \ old i
  have hOutputs : outputs ⊆ exterior := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    exact hOutput i hi hx
  have hExteriorNode (i : κ) (hi : i ∈ I) : Disjoint exterior (node i) := by
    apply Finset.disjoint_left.mpr
    intro x hx hn
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hn⟩))
  have hNativePair : (I : Set κ).PairwiseDisjoint (fun i => (node i \ old i) ∪ output i) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.disjoint_left.mp (hNodePair hi hj hij) (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
    · exact Finset.disjoint_left.mp (hExteriorNode i hi) (hOutput j hj hy) (Finset.mem_sdiff.mp hx).1
    · exact Finset.disjoint_left.mp (hExteriorNode j hj) (hOutput i hi hx) (Finset.mem_sdiff.mp hy).1
    · exact Finset.disjoint_left.mp (hOutputPair hi hj hij) hx hy
  have hNativeTile : FiniteRegionTiling P native := FiniteRegionTiling.biUnion I _ hNativePair hNative
  have hNativeExact : native = pieces ∪ outputs := by
    ext x
    simp only [native, pieces, outputs, Finset.mem_biUnion, Finset.mem_union]
    aesop
  have hCorePartition : pieces ∪ exterior = B \ (reserved ∪ I.biUnion old) := by
    rw [Finset.union_comm]
    exact protected_enclosure_partition B reserved I node old hNodeInside hOld hNodePair
  have hPartition : native ∪ (exterior \ outputs) = B \ (reserved ∪ I.biUnion old) := by
    rw [hNativeExact, ← hCorePartition]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have hOut : x ∈ outputs → x ∈ exterior := fun hx => hOutputs hx
    tauto
  have hApart : Disjoint native (exterior \ outputs) := by
    apply Finset.disjoint_left.mpr
    intro x hx hb
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_union.mp hx with hn | ho
    · exact Finset.disjoint_left.mp (hExteriorNode i hi) (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hn).1
    · exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_biUnion.mpr ⟨i, hi, ho⟩)
  have hCharge := finiteRegionCharge_union P native (exterior \ outputs) hApart
  rw [hPartition, hWhole, hNativeTile.charge_eq_zero, zero_add] at hCharge
  have hBulkTile : FiniteRegionTiling P (exterior \ outputs) := hBulk hCharge.symm
  exact hPartition ▸ hNativeTile.union hBulkTile hApart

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

/-! Keep each native producer and its hole undivided across the phase cuts.
The caps occupy only the cells outside those full native producers. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.close_wholeNativePhaseCapSpine_three_p2mProof_d359b9dd1ac5 {P : Finset (Box 3)}
    {κ σ ν : Type} [Fintype κ] [Fintype σ]
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (A : HalfOpenLatticeBox 3) (lo hi : ℤ)
    (hA : ∀ j, A.lower j ≤ A.upper j) (hLo : A.lower 0 ≤ lo) (hSpan : lo ≤ hi)
    (hHi : hi ≤ A.upper 0) (hPhase : hi ≡ lo [ZMOD (M : ℤ)])
    (S : Finset ν) (W : ν → HalfOpenLatticeBox 3)
    (hW : ∀ i ∈ S, (W i).IsNestedIn (A.axisSlab 0 lo hi))
    (hEnds : ∀ i ∈ S, (W i).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (W i).upper 0 ≡ lo [ZMOD (M : ℤ)])
    (arena foreign ordinary : Finset (Site 3))
    (native old nativeOutput : κ → Finset (Site 3))
    (corner relay capOutput : σ → Finset (Site 3)) :
    let caps := phaseCapCells A 0 lo hi
    let nativeAll := Finset.univ.biUnion native
    let relayAll := Finset.univ.biUnion relay
    let middle := S.biUnion (fun i => (W i).finsetCells)
    let wrapper := caps ∪ middle
    let physical := Finset.univ.biUnion old
    let outputs := Finset.univ.biUnion (Sum.elim nativeOutput capOutput)
    wrapper = caps ∪ (arena ∪ (nativeAll ∪ relayAll)) →
    arena ⊆ middle → relayAll ⊆ middle →
    Disjoint arena (nativeAll ∪ relayAll) →
    Disjoint (arena ∪ (nativeAll ∪ relayAll)) foreign →
    finiteRegionCharge P (A.finsetCells \ physical) = 0 →
    finiteRegionCharge P (wrapper ∩ foreign) = 0 →
    ordinary ∪ Finset.univ.biUnion corner = caps \ (foreign ∪ nativeAll) →
    Disjoint ordinary (Finset.univ.biUnion corner) →
    FiniteRegionTiling P ordinary →
    (Pairwise fun i j : κ ⊕ σ => Disjoint (Sum.elim native relay i) (Sum.elim native relay j)) →
    (Pairwise fun i j => Disjoint (corner i) (corner j)) →
    (∀ i, old i ⊆ native i) →
    (∀ i, FiniteRegionTiling P ((native i \ old i) ∪ nativeOutput i)) →
    (∀ i, FiniteRegionTiling P ((corner i ∪ relay i) ∪ capOutput i)) →
    (∀ i : κ ⊕ σ, Sum.elim nativeOutput capOutput i ⊆ arena) →
    (Pairwise fun i j : κ ⊕ σ => Disjoint (Sum.elim nativeOutput capOutput i) (Sum.elim nativeOutput capOutput j)) →
    (finiteRegionCharge P (arena \ outputs) = 0 → FiniteRegionTiling P (arena \ outputs)) →
    FiniteRegionTiling P ((wrapper \ physical) \ foreign) := by
  intro caps nativeAll relayAll middle wrapper physical outputs hWrap hArena hRelay hArenaApart hAvoid hPhysicalZero
    hForeignZero hCover hOrdDis hOrdTile hCentralPair hCornerPair hOld hNativeTile hCapTile hOut hOutPair hFill
  obtain ⟨hCapSlab, hCapUnion⟩ := phaseCaps_partition A 0 lo hi hLo hSpan hHi
  have hSlab : middle ⊆ (A.axisSlab 0 lo hi).finsetCells := by
    intro u hu
    obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.mp hu
    exact (hW i hi).finsetCells_subset hm
  have hCapMiddle := hCapSlab.mono_right hSlab
  have hMiddleZero : finiteRegionCharge P middle = 0 :=
    hP.phaseAlignedBoxUnion_charge_zero_three M hM S W 0 lo hEnds
  have hNative (i : κ) : native i ⊆ nativeAll :=
    Finset.subset_biUnion_of_mem native (Finset.mem_univ i)
  have hRel (i : σ) : relay i ⊆ relayAll :=
    Finset.subset_biUnion_of_mem relay (Finset.mem_univ i)
  have hPhysNative : physical ⊆ nativeAll := by
    intro u hu
    obtain ⟨i, _, ho⟩ := Finset.mem_biUnion.mp hu
    exact hNative i (hOld i ho)
  have hPhysical : physical ⊆ wrapper := by
    rw [hWrap]
    exact hPhysNative.trans (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have hWrapInside : wrapper ⊆ A.finsetCells := by
    rw [← hCapUnion]
    exact Finset.union_subset Finset.subset_union_left (hSlab.trans Finset.subset_union_right)
  have hForeignPhys : Disjoint physical foreign :=
    hAvoid.mono_left (hPhysNative.trans (Finset.subset_union_left.trans Finset.subset_union_right))
  have hWhole := hP.phaseCapWrapper_residual_charge_zero_three M hM A 0 lo hi hA hLo hSpan hHi
    (Int.modEq_iff_dvd.mp hPhase.symm) middle physical (wrapper ∩ foreign) hSlab hMiddleZero
    (hPhysical.trans hWrapInside) hPhysicalZero (Finset.union_subset hPhysical Finset.inter_subset_left)
    (hForeignPhys.mono_right Finset.inter_subset_right) hForeignZero
  let cornerAll := Finset.univ.biUnion corner
  let node := Sum.elim native (fun i => corner i ∪ relay i)
  let raw := Sum.elim old (fun _ : σ => (∅ : Finset (Site 3)))
  let output := Sum.elim nativeOutput capOutput
  let kept := foreign ∪ ordinary
  have hCorner (i : σ) : corner i ⊆ cornerAll := Finset.subset_biUnion_of_mem corner (Finset.mem_univ i)
  have hOrd : ordinary ⊆ caps \ (foreign ∪ nativeAll) := hCover ▸ Finset.subset_union_left
  have hCorners : cornerAll ⊆ caps \ (foreign ∪ nativeAll) := hCover ▸ Finset.subset_union_right
  have hNativeApart : Disjoint nativeAll ordinary := by
    exact (Finset.sdiff_disjoint.mono_right Finset.subset_union_right).mono_left hOrd |>.symm
  have hRelayApart : Disjoint relayAll ordinary :=
    (hCapMiddle.mono_left (hOrd.trans Finset.sdiff_subset)).symm.mono_left hRelay
  have hCapNative : Disjoint cornerAll nativeAll :=
    (Finset.sdiff_disjoint.mono_right Finset.subset_union_right).mono_left hCorners
  have hCapRelay : Disjoint cornerAll relayAll :=
    (hCapMiddle.mono_left (hCorners.trans Finset.sdiff_subset)).mono_right hRelay
  have hNativeBase : nativeAll ⊆ wrapper \ kept := by
    intro u hu
    have hm : u ∈ nativeAll ∪ relayAll := Finset.mem_union_left _ hu
    refine Finset.mem_sdiff.mpr ⟨hWrap.symm ▸ Finset.mem_union_right _ (Finset.mem_union_right _ hm), ?_⟩
    rintro hf
    rcases Finset.mem_union.mp hf with hf | ho
    · exact Finset.disjoint_left.mp hAvoid (Finset.mem_union_right _ hm) hf
    · exact Finset.disjoint_left.mp hNativeApart hu ho
  have hRelayBase : relayAll ⊆ wrapper \ kept := by
    intro u hu
    have hm : u ∈ nativeAll ∪ relayAll := Finset.mem_union_right _ hu
    refine Finset.mem_sdiff.mpr ⟨hWrap.symm ▸ Finset.mem_union_right _ (Finset.mem_union_right _ hm), ?_⟩
    rintro hf
    rcases Finset.mem_union.mp hf with hf | ho
    · exact Finset.disjoint_left.mp hAvoid (Finset.mem_union_right _ hm) hf
    · exact Finset.disjoint_left.mp hRelayApart hu ho
  have hCornerBase : cornerAll ⊆ wrapper \ kept := by
    intro u hu
    obtain ⟨hc, hv⟩ := Finset.mem_sdiff.mp (hCorners hu)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left middle hc, fun hd => (Finset.mem_union.mp hd).elim
      (fun hf => hv (Finset.mem_union_left _ hf)) (fun ho => Finset.disjoint_left.mp hOrdDis ho hu)⟩
  have hNode (i : κ ⊕ σ) (_ : i ∈ Finset.univ) : node i ⊆ wrapper \ kept := by
    cases i with
    | inl i => exact (hNative i).trans hNativeBase
    | inr i => exact Finset.union_subset ((hCorner i).trans hCornerBase) ((hRel i).trans hRelayBase)
  have hPair : Pairwise fun i j : κ ⊕ σ => Disjoint (node i) (node j) := by
    intro i j hn
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hCentralPair hn
      | inr j =>
        exact Finset.disjoint_union_right.mpr ⟨hCapNative.symm.mono (hNative i) (hCorner j), hCentralPair hn⟩
    | inr i =>
      cases j with
      | inl j =>
        exact Finset.disjoint_union_left.mpr ⟨hCapNative.mono (hCorner i) (hNative j), hCentralPair hn⟩
      | inr j =>
        exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hCornerPair (fun e => hn (congrArg Sum.inr e)), hCapRelay.mono (hCorner i) (hRel j)⟩,
            Finset.disjoint_union_right.mpr ⟨hCapRelay.symm.mono (hRel i) (hCorner j), hCentralPair hn⟩⟩
  have hNodes : Finset.univ.biUnion node = nativeAll ∪ (cornerAll ∪ relayAll) := by
    ext u
    simp only [node, nativeAll, cornerAll, relayAll, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i | i, hi⟩
      · exact Or.inl ⟨i, hi⟩
      · rcases Finset.mem_union.mp hi with hc | hr
        · exact Or.inr (Or.inl ⟨i, hc⟩)
        · exact Or.inr (Or.inr ⟨i, hr⟩)
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨.inl i, hi⟩
      · exact ⟨.inr i, Finset.mem_union_left _ hi⟩
      · exact ⟨.inr i, Finset.mem_union_right _ hi⟩
  have hRaws : Finset.univ.biUnion raw = physical := by
    ext u
    simp only [raw, physical, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i | i, hi⟩
      · exact ⟨i, hi⟩
      · exact (Finset.notMem_empty _ hi).elim
    · rintro ⟨i, hi⟩
      exact ⟨.inl i, hi⟩
  have hFree : wrapper \ (kept ∪ Finset.univ.biUnion node) = arena := by
    rw [hNodes, hWrap]
    ext u
    simp only [kept, Finset.mem_sdiff, Finset.mem_union]
    have hh := Finset.ext_iff.mp hCover u
    simp only [Finset.mem_sdiff, Finset.mem_union] at hh
    have ha : u ∈ arena → u ∉ caps := fun h hc => Finset.disjoint_left.mp hCapMiddle hc (hArena h)
    have hb : u ∈ arena → u ∉ nativeAll ∪ relayAll := fun h hr => Finset.disjoint_left.mp hArenaApart h hr
    have hc : u ∈ arena → u ∉ foreign := fun h hf => Finset.disjoint_left.mp hAvoid (Finset.mem_union_left _ h) hf
    constructor
    · rintro ⟨hcap | h | hn | hr, hOut⟩
      · obtain ho | hx := hh.mpr ⟨hcap, fun h => h.elim
          (fun hf => hOut (Or.inl (Or.inl hf))) (fun hn => hOut (Or.inr (Or.inl hn)))⟩
        · exact (hOut (Or.inl (Or.inr ho))).elim
        · exact (hOut (Or.inr (Or.inr (Or.inl hx)))).elim
      · exact h
      · exact (hOut (Or.inr (Or.inl hn))).elim
      · exact (hOut (Or.inr (Or.inr (Or.inr hr)))).elim
    · intro h
      refine ⟨Or.inr (Or.inl h), ?_⟩
      rintro ((hf | ho) | hn | hx | hr)
      · exact hc h hf
      · exact ha h (hh.mp (Or.inl ho)).1
      · exact hb h (Finset.mem_union_left _ hn)
      · exact ha h (hh.mp (Or.inr hx)).1
      · exact hb h (Finset.mem_union_right _ hr)
  have hPlain : wrapper \ (foreign ∪ physical) = wrapper \ (physical ∪ wrapper ∩ foreign) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · exact fun ⟨hw, hn⟩ => ⟨hw, fun h => h.elim (fun hp => hn (Or.inr hp)) (fun hf => hn (Or.inl hf.2))⟩
    · exact fun ⟨hw, hn⟩ => ⟨hw, fun h => h.elim (fun hf => hn (Or.inr ⟨hw, hf⟩)) (fun hp => hn (Or.inl hp))⟩
  have hOrdInside : ordinary ⊆ wrapper \ (foreign ∪ physical) := by
    intro u hu
    obtain ⟨hc, hv⟩ := Finset.mem_sdiff.mp (hOrd hu)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left middle hc, fun ht =>
      hv ((Finset.mem_union.mp ht).elim (Finset.mem_union_left _) (fun hp => Finset.mem_union_right _ (hPhysNative hp)))⟩
  have hRemove : wrapper \ (kept ∪ Finset.univ.biUnion raw) = (wrapper \ (foreign ∪ physical)) \ ordinary := by
    rw [hRaws]
    ext u
    simp only [kept, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · exact fun ⟨hw, hn⟩ => ⟨⟨hw, fun h => h.elim (fun hf => hn (Or.inl (Or.inl hf))) (fun hp => hn (Or.inr hp))⟩,
        fun ho => hn (Or.inl (Or.inr ho))⟩
    · exact fun ⟨⟨hw, hn⟩, ho⟩ => ⟨hw, fun h => h.elim
        (fun hf => hf.elim (fun hf => hn (Or.inl hf)) ho) (fun hp => hn (Or.inr hp))⟩
  have hZero : finiteRegionCharge P (wrapper \ (kept ∪ Finset.univ.biUnion raw)) = 0 := by
    rw [hRemove, finiteRegionCharge_sdiff_of_subset _ _ _ hOrdInside, hPlain, hWhole, hOrdTile.charge_eq_zero, sub_zero]
  have h := FiniteRegionTiling.close_nativePacketBulk (P := P) Finset.univ wrapper kept node raw output hNode
    (fun i _ => by cases i <;> first | exact hOld _ | exact Finset.empty_subset _)
    (fun _ _ _ _ hne => hPair hne) (fun i _ => hFree.symm ▸ hOut i) (fun _ _ _ _ hne => hOutPair hne)
    (fun i _ => by cases i <;> first | exact hNativeTile _ | simpa [node, raw, output] using hCapTile _)
    (by rw [hFree]; exact hFill) hZero
  rw [hRemove] at h
  have hDone := (Finset.sdiff_union_of_subset hOrdInside) ▸ h.union hOrdTile Finset.sdiff_disjoint
  have hFinal : (wrapper \ physical) \ foreign = wrapper \ (foreign ∪ physical) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · exact fun ⟨⟨hw, hp⟩, hf⟩ => ⟨hw, fun h => h.elim hf hp⟩
    · exact fun ⟨hw, hn⟩ => ⟨⟨hw, fun hp => hn (Or.inr hp)⟩, fun hf => hn (Or.inl hf)⟩
  exact hFinal.symm ▸ hDone

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.close_wholeNativePhaseCapSpine_three_p2mProof_d359b9dd1ac5 := @ContinuousRectangleTilings.TwoAxisCondition.close_wholeNativePhaseCapSpine_three_p2mProof_d359b9dd1ac5
