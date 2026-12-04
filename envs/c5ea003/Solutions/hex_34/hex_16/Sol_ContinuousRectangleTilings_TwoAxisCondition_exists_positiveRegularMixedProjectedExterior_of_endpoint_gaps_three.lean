-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_positiveRegularMixedProjectedExterior_of_endpoint_gaps_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:14:32.825614+00:00
-- url     : https://prove2.me/submissions/7a6285b5-ab30-4ea2-92be-e7c9717caf05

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_b7.hex_a2.Def_RectangleTilingsAtlasEndpointGaps
import Definitions.hex_6a.hex_09.Def_RectangleTilingsHeterogeneousReceiverSites
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_21.hex_fb.Def_RectangleTilingsPeriodicRodExterior
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Theorems.hex_88.hex_95.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveMarkedReceiverFamilies_three
import Theorems.hex_93.hex_6c.Thm_ContinuousRectangleTilings_exists_regularLeadNetworkExterior_of_endpoint_gaps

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

/-! Physical native room separation gives actual outgoing frame separation. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.ExteriorReceiver

theorem frame_bounds {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}
    (X : ExteriorReceiver P M a K gap R) (hR : ∀ j, R.lower j ≤ R.upper j) :
    ∀ j, R.lower j - ((a * M + gap : ℕ) : ℤ) ≤ X.frame.frame.box.lower j ∧
      X.frame.frame.box.upper j ≤ R.upper j + ((a * M + gap : ℕ) : ℤ) := by
  intro j
  have hD : (0 : ℤ) ≤ ((a * M + gap : ℕ) : ℤ) := Int.natCast_nonneg _
  by_cases hj : j = X.axis
  · subst j
    have hl := X.frame.frame.boxLower
    have hu := X.frame.frame.boxUpper
    rw [X.frame_axis] at hl hu
    have he := X.frame_level
    have hr := hR X.axis
    by_cases h : X.reflected = true
    · simp only [if_pos h] at he
      omega
    · simp only [if_neg h] at he
      omega
  · have hi := X.frame.frame.inset j (by rwa [X.frame_axis])
    have hTarget : X.receivingBox.lower j + ((a * M + gap : ℕ) : ℤ) ≤ X.frame.frame.box.lower j ∧
        X.frame.frame.box.upper j + ((a * M + gap : ℕ) : ℤ) ≤ X.receivingBox.upper j := by
      rcases (X.frame.key_pair true).mpr (Or.inr rfl) with he | he
      · rw [← he] at hi
        exact ⟨hi.1, hi.2.2.1⟩
      · rw [← he] at hi
        exact ⟨hi.2.1, hi.2.2.2⟩
    have hLo : X.receivingBox.lower j = R.lower j := by
      simp [receivingBox, HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
    have hHi : X.receivingBox.upper j = R.upper j := by
      simp [receivingBox, HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
    rw [hLo, hHi] at hTarget
    exact ⟨by omega, by omega⟩

/-- A physical room gap twice the packet's normal frame depth suffices
even when the two outputs enter the same coarse cell. -/
theorem frames_separated_of_native_gap {P : Finset (Box 3)} {M a K₁ K₂ gap : ℕ}
    {R S : HalfOpenLatticeBox 3} (X : ExteriorReceiver P M a K₁ gap R)
    (Y : ExteriorReceiver P M a K₂ gap S)
    (hR : ∀ j, R.lower j ≤ R.upper j) (hS : ∀ j, S.lower j ≤ S.upper j)
    (hGap : R.SeparatedBy S (2 * ((a * M + gap : ℕ) : ℤ))) :
    X.frame.frame.box.SeparatedBy Y.frame.frame.box 0 := by
  obtain ⟨j, hs | hs⟩ := hGap
  all_goals
    have hx := X.frame_bounds hR j
    have hy := Y.frame_bounds hS j
  · exact ⟨j, Or.inl (by omega)⟩
  · exact ⟨j, Or.inr (by omega)⟩

end ContinuousRectangleTilings.ExteriorReceiver

end

/-! The positive common projected exterior on a chart with local endpoint cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

/-- Restore the literal native exterior using the actual coarse marks.
Stationary rod annuli and removed-room shell cells may use their own
cuts. Two sources may use the same receiver when their enclosures
have the stated physical gap. -/
theorem TwoAxisCondition.exists_positiveMixedNativeProjectedClosure_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N packetBound : ℕ, minimum ≤ a → ∃ fat clearance : ℕ,
      0 < fat ∧ 0 < clearance ∧ ∀ gap : ℕ, clearance ≤ gap →
      ∀ {κ : Type} [Fintype κ]
        (base reserved : Finset (Site 3)) (R : κ → HalfOpenLatticeBox 3)
        (core : κ → Finset (Site 3)) (X : ∀ i, ExteriorReceiver Q M a K gap (R i)),
      let raw := Finset.univ.biUnion fun i => (R i).finsetCells
      let bulk := base \ (reserved ∪ raw)
      ∀ (A : ExteriorFatChart fat bulk) (mark : κ → Fin A.count),
        (∀ i, (R i).finsetCells ⊆ base \ reserved) →
        (∀ i, core i ⊆ (R i).finsetCells) →
        (Pairwise fun i j => (R i).SeparatedBy (R j) (2 * ((a * M + gap : ℕ) : ℤ))) →
        (∀ i, FiniteRegionTiling Q (((R i).finsetCells \ core i) ∪ (X i).output)) →
        A.count ≤ N → Fintype.card κ ≤ packetBound →
        (∀ i j, (R i).lower j < (R i).upper j) →
        (∀ i, let B := A.cell (mark i)
          B.lower (X i).axis ≤ (X i).receivingBox.lower (X i).axis ∧
            (X i).receivingBox.upper (X i).axis ≤ B.upper (X i).axis) →
        (∀ i, let B := A.cell (mark i)
          ∀ j ≠ (X i).axis, B.lower j ≤ (X i).frame.frame.box.lower j ∧
            (X i).frame.frame.box.upper j ≤ B.upper j) →
        (∀ i, let B := A.cell (mark i)
          ∀ j ≠ (X i).axis, (R i).lower j ≤ B.lower j ∧ B.upper j ≤ (R i).upper j) →
        (∀ i, let B := A.cell (mark i)
          if (X i).reflected then B.upper (X i).axis = (R i).lower (X i).axis
          else B.lower (X i).axis = (R i).upper (X i).axis) →
        finiteRegionCharge Q (base \ (reserved ∪ Finset.univ.biUnion core)) = 0 →
        FiniteRegionTiling Q (base \ (reserved ∪ Finset.univ.biUnion core)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hQ.exists_positiveMarkedReceiverFamilies_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a K N packetBound hA => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := fill a K N packetBound hA
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro gap hGap κ _ base reserved R core X raw bulk A mark hRaw hCore hPair hLocal
    hN hCount hPos hNormal hTangent hCover hFace hZero
  have hOmit (i : κ) : Disjoint bulk (R i).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x hx hi
    exact (Finset.mem_sdiff.mp hx).2
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩))
  have hFrameSep (i k : κ) (hne : i ≠ k) (_ : mark i = mark k) :
      (X i).frame.frame.box.SeparatedBy (X k).frame.frame.box 0 :=
    (X i).frames_separated_of_native_gap (X k) (fun j => (hPos i j).le) (fun j => (hPos k j).le) (hPair hne)
  obtain ⟨hPackets, hPacketsPair, hBulk⟩ :=
    fill gap hGap A hN R X mark hCount hOmit hPos hNormal hTangent hCover hFace hFrameSep
  exact FiniteRegionTiling.close_nativePacketBulk (P := Q) Finset.univ base reserved
    (fun i => (R i).finsetCells) core (fun i => (X i).output)
    (fun i _ => hRaw i) (fun i _ => hCore i)
    (fun _ _ _ _ h => (hPair h).disjoint_finsetCells (by positivity))
    (fun i _ x hx => hPackets (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩))
    (fun _ _ _ _ h => hPacketsPair h) (fun i _ => hLocal i) hBulk hZero

end ContinuousRectangleTilings

end

/-! Positive projected exteriors for any separated finite set of literal cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior



/-- The common exterior is constructed from physical endpoint data.
Receivers can be actual adjacent background cells or retained room
annulus cells. Their native packets are absorbed on those very cells. -/
theorem TwoAxisCondition.exists_positiveRegularMixedProjectedExterior_of_endpoint_gaps_three_p2mProof_b9535279e73a
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N nativeBound : ℕ, minimum ≤ a → ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ gap : ℕ, clearance ≤ gap →
      ∀ {κ σ V ε : Type} [Fintype κ] [Fintype σ] [Fintype V]
        (tubes : Finset ε) (B : HalfOpenLatticeBox 3) (R : κ → HalfOpenLatticeBox 3)
        (stationary : σ → HalfOpenLatticeBox 3) (room inner : V → HalfOpenLatticeBox 3)
        (arms : V → Finset AnnularRoomIndex) (outer tubeCore : ε → HalfOpenLatticeBox 3)
        (axis : ε → Fin 3) (g : ε → ℤ)
        (core : κ → Finset (Site 3)) (X : ∀ p, ExteriorReceiver Q M a K gap (R p))
        (receiver : κ → HalfOpenLatticeBox 3),
      let raw : κ ⊕ σ → HalfOpenLatticeBox 3 := Sum.elim R stationary
      let node : (κ ⊕ σ) ⊕ V → HalfOpenLatticeBox 3 := Sum.elim raw room
      let I := (Finset.univ : Finset ((κ ⊕ σ) ⊕ V))
      let all := (I.disjSum tubes).disjSum (Finset.univ : Finset V)
      let atlasBox : (((κ ⊕ σ) ⊕ V) ⊕ ε) ⊕ V → HalfOpenLatticeBox 3 :=
        Sum.elim (Sum.elim node tubeCore) inner
      let levels := ProjectedRodExterior.endpointLevels all B atlasBox
      let n := 2 * all.card + 2
      let background := B.finsetCells \ (I.biUnion (fun i => (node i).finsetCells) ∪
        tubes.biUnion fun e => (tubeCore e).finsetCells)
      let occupied (v : V) := (inner v).finsetCells ∪
        (arms v).biUnion fun t => (annularGridCell (room v) (inner v) t).finsetCells
      let reserved := ((Finset.univ.biUnion fun p => (stationary p).finsetCells) ∪
        tubes.biUnion fun e => (tubeCore e).finsetCells) ∪ Finset.univ.biUnion occupied
      EndpointGaps all B atlasBox fat →
      (∀ i, (node i).IsNestedIn B) → (∀ i j, (node i).lower j < (node i).upper j) →
      (∀ i, ProjectedRodExterior.NonspanningTwo B (node i)) →
      (Pairwise fun i k => (node i).SeparatedBy (node k) 1) →
      (∀ e ∈ tubes, StraightCorridorShell (outer e) (tubeCore e) (axis e) (g e)) →
      (∀ e ∈ tubes, 0 < g e) →
      (∀ e ∈ tubes, (outer e).IsNestedIn B) →
      (∀ e ∈ tubes, ∀ i, Disjoint (outer e).cells (node i).cells) →
      (∀ e ∈ tubes, TubeEndAttachment I B node (outer e) (tubeCore e) (axis e)) →
      (∀ e ∈ tubes, ∀ f ∈ tubes, e ≠ f → Disjoint (outer e).cells (tubeCore f).cells) →
      (∀ v, AnnularRoomMargins (room v) (inner v) (fat : ℤ)) →
      (∀ v, arms v ⊆ annularRoomArms) →
      (∀ v e, e ∈ tubes → ∀ x ∈ (room v).cells,
        x ∈ StraightCorridorShell.endSites (outer e) (tubeCore e) (axis e) →
        ∀ j ≠ axis e, (inner v).lower j ≤ x j ∧ x j < (inner v).upper j) →
      background.Nonempty → (n * n) ^ 3 + 26 * Fintype.card V ≤ N → Fintype.card κ ≤ nativeBound →
      (∀ p, (receiver p).IsGridCell levels ∧ (receiver p).lower ∈ background ∨
        ∃ (v : V) (t : AnnularRetainedRoom (room v) (inner v) (arms v)), receiver p = t.cell) →
      (∀ p, (R p).finsetCells ⊆ B.finsetCells \ reserved) →
      (∀ p, core p ⊆ (R p).finsetCells) →
      (Pairwise fun p r => (R p).SeparatedBy (R r) (2 * ((a * M + gap : ℕ) : ℤ))) →
      (∀ p, FiniteRegionTiling Q (((R p).finsetCells \ core p) ∪ (X p).output)) →
      (∀ p, (receiver p).lower (X p).axis ≤ (X p).receivingBox.lower (X p).axis ∧
        (X p).receivingBox.upper (X p).axis ≤ (receiver p).upper (X p).axis) →
      (∀ p j, j ≠ (X p).axis → (receiver p).lower j ≤ (X p).frame.frame.box.lower j ∧
        (X p).frame.frame.box.upper j ≤ (receiver p).upper j) →
      (∀ p j, j ≠ (X p).axis → (R p).lower j ≤ (receiver p).lower j ∧ (receiver p).upper j ≤ (R p).upper j) →
      (∀ p, if (X p).reflected then (receiver p).upper (X p).axis = (R p).lower (X p).axis
        else (receiver p).lower (X p).axis = (R p).upper (X p).axis) →
      finiteRegionCharge Q (B.finsetCells \ (reserved ∪ Finset.univ.biUnion core)) = 0 →
      FiniteRegionTiling Q (B.finsetCells \ (reserved ∪ Finset.univ.biUnion core)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hQ.exists_positiveMixedNativeProjectedClosure_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a K N nativeBound ha => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := fill a K N nativeBound ha
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro gap hGap κ σ V ε _ _ _ tubes B R stationary room inner arms outer tubeCore axis g core X receiver
    raw node I all atlasBox levels n background occupied reserved hGaps hNodes hPos hNonspan hApart
    hShell hPosG hOut hAvoid hEnds hTube hRoom hArms hCenter hBackground hN hCount hMark
    hRaw hCore hRGap hLocal hNormal hTangent hCover hFace hZero
  let coreTubes := tubes.biUnion fun e => (tubeCore e).finsetCells
  let roomPieces := Finset.univ.biUnion occupied
  let rawAll := Finset.univ.biUnion fun p => (raw p).finsetCells
  let running := Finset.univ.biUnion fun p => (R p).finsetCells
  have hSplit : rawAll = running ∪ (Finset.univ.biUnion fun p => (stationary p).finsetCells) := by
    ext x
    simp only [rawAll, raw, running, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨p | p, hp⟩
      · exact Or.inl ⟨p, hp⟩
      · exact Or.inr ⟨p, hp⟩
    · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
      · exact ⟨Sum.inl p, hp⟩
      · exact ⟨Sum.inr p, hp⟩
  have chosen : ∃ C : ExteriorFatChart fat (B.finsetCells \ ((rawAll ∪ coreTubes) ∪ roomPieces)),
      C.count ≤ N ∧ ∀ p, ∃ v : Fin C.count, C.cell v = receiver p := by
    obtain ⟨C, hC, hGrid, hAnnulus⟩ := exists_regularLeadNetworkExterior_of_endpoint_gaps tubes B raw room inner arms
      outer tubeCore axis g fat hFat hGaps hNodes hPos hNonspan hApart hShell hPosG
      hOut hAvoid hEnds hTube hRoom hArms hCenter hBackground
    refine ⟨C, hC.trans hN, fun p => ?_⟩
    rcases hMark p with ⟨hg, hl⟩ | ⟨v, t, ht⟩
    · exact hGrid (receiver p) hg hl
    · rw [ht]
      exact hAnnulus v t
  have hExact : (rawAll ∪ coreTubes) ∪ roomPieces = reserved ∪ running := by
    rw [hSplit]
    change (running ∪ (Finset.univ.biUnion fun p => (stationary p).finsetCells)) ∪ coreTubes ∪ roomPieces =
      (((Finset.univ.biUnion fun p => (stationary p).finsetCells) ∪ coreTubes) ∪ roomPieces) ∪ running
    ac_rfl
  rw [hExact] at chosen
  obtain ⟨C, hC, hChosen⟩ := chosen
  choose mark hMark using hChosen
  have hRPos (p : κ) (j : Fin 3) : (R p).lower j < (R p).upper j := hPos (.inl (.inl p)) j
  apply fill gap hGap B.finsetCells reserved R core X C mark hRaw hCore hRGap hLocal hC hCount hRPos
  · intro p
    rw [hMark p]
    exact hNormal p
  · intro p
    simpa only [hMark p] using hTangent p
  · intro p
    simpa only [hMark p] using hCover p
  · intro p
    rw [hMark p]
    exact hFace p
  · exact hZero



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveRegularMixedProjectedExterior_of_endpoint_gaps_three_p2mProof_b9535279e73a := @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveRegularMixedProjectedExterior_of_endpoint_gaps_three_p2mProof_b9535279e73a
