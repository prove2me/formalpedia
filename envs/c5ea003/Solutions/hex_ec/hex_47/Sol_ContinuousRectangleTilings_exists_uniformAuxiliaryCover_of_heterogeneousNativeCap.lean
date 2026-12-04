-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_uniformAuxiliaryCover_of_heterogeneousNativeCap
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:32:22.701621+00:00
-- url     : https://prove2.me/submissions/a23df7a5-8cab-4e01-99e5-a7b4bf64bbe2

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_d5.hex_5e.Def_RectangleTilingsAuxiliaryCutAtlasCover
import Definitions.hex_e1.hex_62.Def_RectangleTilingsCompressedNativeInput
import Definitions.hex_fa.hex_b9.Def_RectangleTilingsCutAtlasReadback
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_17.hex_5d.Def_RectangleTilingsCompressedCutFamilies
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_b0.hex_6c.Def_RectangleTilingsCompressExteriorCharts
import Definitions.hex_58.hex_32.Def_RectangleTilingsCompressProtectedChart
import Definitions.hex_57.hex_24.Def_RectangleTilingsCohortCapPattern
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Theorems.hex_ed.hex_8e.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveProjectedWindowOutlet_three
import Theorems.hex_c9.hex_7b.Thm_ContinuousRectangleTilings_ExteriorFatChart_attach_preserving
import Theorems.hex_19.hex_6e.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveNativeBranchBulk_three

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

/-! Exact region and receiving-plane readback in one auxiliary atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings





theorem stretchRegion_union (φ : Fin 3 → ℤ → ℤ) (U V : Finset (Site 3)) :
    stretchRegion φ (U ∪ V) = stretchRegion φ U ∪ stretchRegion φ V := by
  ext x
  change x ∈ (U ∪ V).biUnion _ ↔ x ∈ U.biUnion _ ∪ V.biUnion _
  simp only [Finset.mem_biUnion, Finset.mem_union]
  exact ⟨fun ⟨y, h, hp⟩ => h.elim (fun hu => Or.inl ⟨y, hu, hp⟩) (fun hv => Or.inr ⟨y, hv, hp⟩),
    fun h => h.elim (fun ⟨y, hu, hp⟩ => ⟨y, Or.inl hu, hp⟩) (fun ⟨y, hv, hp⟩ => ⟨y, Or.inr hv, hp⟩)⟩

/-- The same receiving depth fits a compressed cell at the compressed
shared plane. Only the two original receiving-cell cuts are needed. -/
theorem compressCutBox_receiverPlane {levels : Fin 3 → Finset ℤ} {period : ℕ+} {keep : ℕ}
    (C : ∀ j, FiniteCutCompression (levels j) period keep)
    (R B : HalfOpenLatticeBox 3) (hB : UsesCuts levels B)
    (i : Fin 3) (side : Bool) (depth : ℕ) (hKeep : depth ≤ keep)
    (hWidth : (depth : ℤ) ≤ B.upper i - B.lower i)
    (hFace : if side then B.upper i = R.lower i else B.lower i = R.upper i) :
    let R' := compressCutBox C R
    let B' := compressCutBox C B
    let E := R'.farLayerBox i side depth
    B'.lower i ≤ E.lower i ∧ E.upper i ≤ B'.upper i ∧
      (if side then B'.upper i = R'.lower i else B'.lower i = R'.upper i) := by
  intro R' B' E
  have hDepth : (depth : ℤ) ≤ B'.upper i - B'.lower i :=
    compressCutBox_width_ge C hB depth (Int.natCast_nonneg _) (Int.ofNat_le.mpr hKeep) i hWidth
  have he : if side then B'.upper i = R'.lower i else B'.lower i = R'.upper i := by
    cases side
    · exact congrArg (C i).compressed hFace
    · exact congrArg (C i).compressed hFace
  refine ⟨?_, ?_, he⟩
  all_goals
    dsimp only [E]
    first
    | rw [HalfOpenLatticeBox.farLayerBox_normal_lower]
    | rw [HalfOpenLatticeBox.farLayerBox_normal_upper]
    cases side <;> simp at he ⊢ <;> omega

end ContinuousRectangleTilings

end

/-! Bounded auxiliary primitive readback for a common heterogeneous cut atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings





/-- The count of positive upper primitives is bounded using the
compressed atlas volume. Stretching replaces each actual tile by its
one physical primitive and restores its original literal support. -/
theorem exists_auxiliaryPrimitiveCover_of_compressedTiling
    (M c d period : ℕ+) {S : Fin 3 → Finset ℤ} {keep bound : ℕ}
    (C : ∀ j, FiniteCutCompression (S j) period keep) (width : ℕ)
    (hc : width ≤ c) (hd : width ≤ d) (hM : (M : ℕ) ∣ (period : ℕ))
    (U : Finset (Site 3))
    (hInside : U ⊆ (compressedCutAtlasCube period keep bound).finsetCells)
    (hTiling : FiniteRegionTiling (auxiliaryBarPalette M c d) U) :
    Nonempty (AuxiliaryBasePrimitiveCover M width
      (compressedCutAtlasCube period keep bound).finsetCells.card (stretchRegion (fun j => (C j).stretch) U)) := by
  obtain ⟨tiles, hTiles, hCover⟩ := hTiling
  let cap := (compressedCutAtlasCube period keep bound).finsetCells.card
  let φ := fun j => (C j).stretch
  have hMax : tiles.card ≤ cap := finiteTileCount_le_regionCard tiles hTiles (hCover.symm ▸ hInside)
  exact ⟨(AuxiliaryBasePrimitiveCover.stretchAuxiliaryTiles M c d width cap period hc hd hM φ
      (fun j => (C j).mono) (fun j => (C j).admissible) tiles hMax hTiles).castRegion (congrArg _ hCover)⟩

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

/-! The bounded connected early auxiliary chart from an actual F/G terminal. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



/-- Merge the actual F/G input chart with the checked seven-box core
chart. The landing cell stays a literal chart cell, giving its full
far face as the outgoing auxiliary outlet window. -/
theorem CohortInputBoxChart.attach_nativePath
    {input path : Finset (Site 3)} {width : ℤ}
    (C : ExteriorFatChart width path) (first last : Fin C.count)
    (A : CohortInputBoxChart width input (C.cell first))
    (hDis : Disjoint input path) :
    ∃ D : ExteriorFatChart width (input ∪ path),
      D.count = A.count + C.count ∧ ∃ v, D.cell v = C.cell last := by
  let C₀ : ExteriorFatChart width input :=
    ⟨A.count, A.box, A.entrance, A.union_eq,
      fun k l h => Set.disjoint_left.mpr fun x hx hy =>
        Finset.disjoint_left.mp (A.disjoint h) (((A.box k).mem_finsetCells_iff x).mpr hx)
          (((A.box l).mem_finsetCells_iff x).mpr hy),
      A.fat, A.connected⟩
  have hConn : ∀ p : Unit, ∃ v w,
      FatRectangularFaceAdjacent width (C₀.cell v) ((fun _ : Unit => C) p |>.cell w) :=
    fun _ => ⟨A.entrance, first, A.attaches⟩
  obtain ⟨D, hD, _, hLast⟩ := C₀.attach_preserving (fun _ : Unit => path) (fun _ => C)
    (fun _ => hDis) (fun p q h => (h (Subsingleton.elim p q)).elim) hConn
  have hEq : input ∪ (Finset.univ : Finset Unit).biUnion (fun _ => path) = input ∪ path := by simp
  refine hEq ▸ ⟨D, ?_, hLast () last⟩
  simpa [C₀] using hD

end ContinuousRectangleTilings

end

/-! Feed a count-independent native inner branch into a later regular cap. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

/-- The fixed F/G input and its seven literal path bricks can be
positively filled over the auxiliary palette together with an outgoing
packet in a prescribed far subwindow. This keeps the early native
clearance independent of the size of the receiving network. -/
theorem TwoAxisCondition.exists_positiveNativeBranchOutlet_three
    {H : Finset (Box 3)} (hH : TwoAxisCondition H) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ H, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap depth : ℕ, clear ≤ gap → a * M + gap ≤ depth →
      ∀ {input path : Finset (Site 3)} (C : ExteriorFatChart fat path) (first last : Fin C.count)
        (_A : CohortInputBoxChart fat input (C.cell first)) (R S : HalfOpenLatticeBox 3)
        (i : Fin 3) (reflected : Bool),
      C.count ≤ 7 → Disjoint input path → input ∪ path ⊆ R.finsetCells →
      (C.cell last).IsNestedIn R → S.IsNestedIn (C.cell last) →
      (if reflected then S.lower i = R.lower i else S.upper i = R.upper i) →
      ((a * M + gap : ℕ) : ℤ) ≤ S.upper i - S.lower i →
      (∀ j ≠ i, 2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ S.upper j - S.lower j) →
      ∃ X : ExteriorReceiver H M a K gap R,
        X.source = S ∧ X.axis = i ∧ X.reflected = reflected ∧ X.height = depth ∧
        (∀ j ≠ i, S.lower j ≤ X.frame.frame.box.lower j ∧ X.frame.frame.box.upper j ≤ S.upper j) ∧
        FiniteRegionTiling H ((input ∪ path) ∪ X.output) ∧
        finiteRegionCharge H X.output = -finiteRegionCharge H (input ∪ path) := by
  obtain ⟨D, hD, fill⟩ := hH.exists_positiveProjectedWindowOutlet_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a ha hMod => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ := fill a ha hMod 9
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap depth hGap hD' input path C first last A R S i reflected hCount hDis hSub hNest hS
    hFace hSD hSW
  obtain ⟨B, hB, v, hv⟩ := A.attach_nativePath C first last hDis
  have hCountB : B.count ≤ 9 := by have := A.count_le; omega
  exact fill gap depth hGap hD' R B v S i reflected hCountB hSub (hv.symm ▸ hNest) (hv.symm ▸ hS)
    hFace hSD hSW

end ContinuousRectangleTilings

end

/-! Join actual early auxiliary pieces to their late punctured bulk. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

/-- Two native branches may lie in the same raw enclosure. Their
literal occupied regions are disjoint, so the proof only uses those
regions when joining the auxiliary tilings. -/
theorem FiniteRegionTiling.join_nativeBranchPackets {H : Finset (Box 3)}
    {κ : Type} [Fintype κ] (bulk arrays : Finset (Site 3))
    (branch packet : κ → Finset (Site 3))
    (hBranchPair : Pairwise (fun i j => Disjoint (branch i) (branch j)))
    (hBranchBulk : ∀ i, Disjoint (branch i) bulk)
    (hPacket : ∀ i, packet i ⊆ bulk \ arrays)
    (hPacketPair : Pairwise fun i j => Disjoint (packet i) (packet j))
    (localPositive : ∀ i, FiniteRegionTiling H (branch i ∪ packet i))
    (hZero : finiteRegionCharge H ((bulk \ arrays) ∪ Finset.univ.biUnion branch) = 0)
    (bulkPositive : finiteRegionCharge H ((bulk \ arrays) \ Finset.univ.biUnion packet) = 0 →
      FiniteRegionTiling H ((bulk \ arrays) \ Finset.univ.biUnion packet)) :
    FiniteRegionTiling H ((bulk \ arrays) ∪ Finset.univ.biUnion branch) := by
  classical
  let raw := Finset.univ.biUnion branch
  let rest := bulk \ arrays
  let base := rest ∪ raw
  have hRaw (i : κ) : branch i ⊆ raw := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
  have hRest : Disjoint rest raw := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp (hBranchBulk i) hi (Finset.mem_sdiff.mp hx).1
  have hExt : base \ ((∅ : Finset (Site 3)) ∪ raw) = rest := by
    simp only [base, Finset.empty_union]
    exact Finset.union_sdiff_cancel_right hRest
  have hOutput (i : κ) (_hi : i ∈ (Finset.univ : Finset κ)) :
      packet i ⊆ base \ (∅ ∪ Finset.univ.biUnion branch) := by
    rw [hExt]
    exact hPacket i
  have hEmpty : (Finset.univ.biUnion (fun _ : κ => (∅ : Finset (Site 3)))) = ∅ := by
    ext x
    simp
  have hWhole : finiteRegionCharge H (base \ ((∅ : Finset (Site 3)) ∪ Finset.univ.biUnion (fun _ : κ => ∅))) = 0 := by
    simpa [hEmpty, base, rest, raw] using hZero
  have hTiling := FiniteRegionTiling.close_nativePacketBulk (P := H) (Finset.univ : Finset κ)
    base ∅ branch (fun _ => ∅) packet (fun i _ => by simpa using (hRaw i).trans Finset.subset_union_right)
    (fun _ _ => Finset.empty_subset _) (fun _ _ _ _ h => hBranchPair h) hOutput
    (fun _ _ _ _ h => hPacketPair h) (fun i _ => by simpa using localPositive i) (by rw [hExt]; exact bulkPositive)
    hWhole
  simpa [hEmpty, base, rest, raw] using hTiling

end ContinuousRectangleTilings

end

/-! Positive auxiliary closure of a heterogeneous native/regular cohort. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 12000
noncomputable section

namespace ContinuousRectangleTilings

/-- Construct the positive auxiliary upper tiling from literal branch
charts, actual receiving cells and array holes. The early clearance
and packet count are chosen before the regular chart size. The same
theorem can be used inside the common compressed cut atlas. -/
theorem TwoAxisCondition.exists_positiveHeterogeneousNativeCap_three
    {H : Finset (Box 3)} (hH : TwoAxisCondition H) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ H, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ N arrayCount arrayBound : ℕ, ∃ regularFat regularClear : ℕ,
        0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * M + gap ≤ depth →
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart regularFat region)
        {κ τ : Type} [Fintype κ] [Fintype τ]
        (input path : κ → Finset (Site 3)) (C : ∀ i, ExteriorFatChart nativeFat (path i))
        (first last : ∀ i, Fin (C i).count)
        (_F : ∀ i, CohortInputBoxChart nativeFat (input i) ((C i).cell (first i)))
        (R S : κ → HalfOpenLatticeBox 3) (axis : κ → Fin 3) (side : κ → Bool)
        (mark : κ ⊕ τ → Fin A.count) (oldCount : τ → ℕ)
        (old : ∀ t, Fin (oldCount t) → HalfOpenLatticeBox 3),
      Function.Injective mark → A.count ≤ N →
      (∀ i, (C i).count ≤ 7) → (∀ i, Disjoint (input i) (path i)) →
      (Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j)) →
      (∀ i, input i ∪ path i ⊆ (R i).finsetCells) →
      (∀ i, Disjoint region (R i).finsetCells) → (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, ((C i).cell (last i)).IsNestedIn (R i) ∧ (S i).IsNestedIn ((C i).cell (last i))) →
      (∀ i, if side i then (S i).lower (axis i) = (R i).lower (axis i)
        else (S i).upper (axis i) = (R i).upper (axis i)) →
      (∀ i, ((a * M + gap : ℕ) : ℤ) ≤ (S i).upper (axis i) - (S i).lower (axis i)) →
      (∀ i j, j ≠ axis i → 2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ (S i).upper j - (S i).lower j) →
      (∀ i, let B := A.cell (mark (.inl i))
        B.lower (axis i) ≤ ((R i).farLayerBox (axis i) (side i) depth).lower (axis i) ∧
          ((R i).farLayerBox (axis i) (side i) depth).upper (axis i) ≤ B.upper (axis i)) →
      (∀ i, let B := A.cell (mark (.inl i))
        ∀ j ≠ axis i, B.lower j ≤ (S i).lower j ∧ (S i).upper j ≤ B.upper j) →
      (∀ i, let B := A.cell (mark (.inl i))
        ∀ j ≠ axis i, (R i).lower j ≤ B.lower j ∧ B.upper j ≤ (R i).upper j) →
      (∀ i, let B := A.cell (mark (.inl i))
        if side i then B.upper (axis i) = (R i).lower (axis i)
        else B.lower (axis i) = (R i).upper (axis i)) →
      (∀ t, oldCount t ≤ arrayCount) →
      (∀ t p, (old t p).IsNestedIn (A.cell (mark (.inr t)))) →
      (∀ t p j, (minimum : ℤ) ≤ (old t p).upper j - (old t p).lower j ∧
        (old t p).upper j - (old t p).lower j ≤ (arrayBound : ℤ)) →
      (∀ t p, A.HoleClear regularClear (mark (.inr t)) (old t p)) →
      (∀ t, Pairwise fun p q => (old t p).SeparatedBy (old t q) (regularClear : ℤ)) →
      let arrays := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (old t p).finsetCells
      let active := (region \ arrays) ∪ Finset.univ.biUnion (fun i => input i ∪ path i)
      finiteRegionCharge H active = 0 → FiniteRegionTiling H active := by
  classical
  obtain ⟨D₀, hD₀, outlet⟩ := hH.exists_positiveNativeBranchOutlet_three
  obtain ⟨D₁, _, bulk⟩ := hH.exists_positiveNativeBranchBulk_three
  refine ⟨max D₀ D₁, hD₀.trans_le (le_max_left _ _), fun M hM hD => ?_⟩
  obtain ⟨min₀, hMin₀, outlet⟩ := outlet M hM ((le_max_left _ _).trans hD)
  obtain ⟨min₁, _, bulk⟩ := bulk M hM ((le_max_right _ _).trans hD)
  refine ⟨max min₀ min₁, hMin₀.trans_le (le_max_left _ _), fun a hMin hMod => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hFat, hClear, outlet⟩ := outlet a ((le_max_left _ _).trans hMin) hMod
  refine ⟨K, nativeFat, nativeClear, hFat, hClear, fun N arrayCount arrayBound => ?_⟩
  obtain ⟨regularFat, regularClear, hFat', hClear', bulk⟩ :=
    bulk a K N arrayCount arrayBound ((le_max_right _ _).trans hMin)
  refine ⟨regularFat, regularClear, hFat', hClear', ?_⟩
  intro gap depth hGap hGap' hDepth region A κ τ _ _ input path C first last F R S axis side
    mark oldCount old hMark hN hCount hDis hPair hFit hOmit hPos hNest hFace hD hW
    hNormal hTangent hCover hShared hArrayCount hArrayNest hArraySize hArrayClear hArraySep arrays active hZero
  choose X hSource hAxis hSide hHeight hFrame hLocal hCharge using fun i =>
    outlet gap depth hGap hDepth (C i) (first i) (last i) (F i) (R i) (S i) (axis i) (side i)
      (hCount i) (hDis i) (hFit i) (hNest i).1 (hNest i).2 (hFace i) (hD i) (hW i)
  have hNormal' (i : κ) : let B := A.cell (mark (.inl i))
      B.lower (X i).axis ≤ (X i).receivingBox.lower (X i).axis ∧
        (X i).receivingBox.upper (X i).axis ≤ B.upper (X i).axis := by
    simpa only [ExteriorReceiver.receivingBox, hAxis i, hSide i, hHeight i] using hNormal i
  have hTangent' (i : κ) : let B := A.cell (mark (.inl i))
      ∀ j ≠ (X i).axis, B.lower j ≤ (X i).frame.frame.box.lower j ∧
        (X i).frame.frame.box.upper j ≤ B.upper j := by
    dsimp only
    intro j hj
    have h := hTangent i j (by simpa only [hAxis i] using hj)
    have h' := hFrame i j (by simpa only [hAxis i] using hj)
    exact ⟨h.1.trans h'.1, h'.2.trans h.2⟩
  obtain ⟨hPacket, hPacketPair, hBulk⟩ := bulk gap hGap' A R X mark oldCount old hMark hN hOmit hPos
    hNormal' hTangent' (fun i => by simpa only [hAxis i] using hCover i)
    (fun i => by simpa only [hAxis i, hSide i] using hShared i)
    hArrayCount hArrayNest
    (fun t p j => ⟨(Int.ofNat_le.mpr (le_max_right min₀ min₁)).trans (hArraySize t p j).1,
      (hArraySize t p j).2⟩) hArrayClear hArraySep
  have hOutside (i : κ) : Disjoint (input i ∪ path i) region :=
    ((hOmit i).mono_right (hFit i)).symm
  exact FiniteRegionTiling.join_nativeBranchPackets (H := H) (κ := κ) region arrays
    (fun i => input i ∪ path i) (fun i => (X i).output) hPair hOutside hPacket hPacketPair hLocal hZero hBulk

end ContinuousRectangleTilings

end

/-! Keep the original F/G input and its literal entrance in the shared cut atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

namespace CohortInputBoxChart

variable {fat : ℤ} {input : Finset (Site 3)} {window : HalfOpenLatticeBox 3}
  (A : CohortInputBoxChart fat input window)





theorem stretch_compressed_input {levels : Fin 3 → Finset ℤ} {period : ℕ+} {keep : ℕ}
    (C : ∀ j, FiniteCutCompression (levels j) period keep) (hCuts : ∀ v, UsesCuts levels (A.box v)) :
    stretchRegion (fun j => (C j).stretch)
      (Finset.univ.biUnion fun v => (compressCutBox C (A.box v)).finsetCells) = input :=
  A.asExteriorChart.stretch_compressed_chart C hCuts

end CohortInputBoxChart

end ContinuousRectangleTilings

end

/-! Build the common compressed positive upper cap from the physical charts. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 14000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Compress the actual early and late charts before constructing the
auxiliary packet system, then stretch its genuine positive tiling.
The original early clearance precedes the late chart counts. -/
theorem exists_uniformAuxiliaryCover_of_heterogeneousNativeCap_p2mProof_f8e4e30760a1
    (M c d : ℕ+) (width : ℕ) (hc : width ≤ c) (hd : width ≤ d) (hcd : Nat.Coprime c d) :
    ∃ D : ℕ, 0 < D ∧ ∀ (period : ℕ+)
      (_hPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ))
      (_hM : (M : ℕ) ∣ (period : ℕ)), D ≤ (period : ℕ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (period : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ N arrayCount arrayBound : ℕ, ∃ regularFat regularClear : ℕ,
        0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * period + gap ≤ depth →
      ∀ count : ℕ, ∃ bound : ℕ,
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart regularFat region)
        {κ τ : Type} [Fintype κ] [Fintype τ]
        (input path : κ → Finset (Site 3)) (C : ∀ i, ExteriorFatChart nativeFat (path i))
        (first last : ∀ i, Fin (C i).count)
        (_F : ∀ i, CohortInputBoxChart nativeFat (input i) ((C i).cell (first i)))
        (R S : κ → HalfOpenLatticeBox 3) (axis : κ → Fin 3) (side : κ → Bool)
        (mark : κ ⊕ τ → Fin A.count) (oldCount : τ → ℕ)
        (old : ∀ t, Fin (oldCount t) → HalfOpenLatticeBox 3),
      Function.Injective mark → A.count ≤ N →
      (∀ i, (C i).count ≤ 7) → (∀ i, Disjoint (input i) (path i)) →
      (Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j)) →
      (∀ i, input i ∪ path i ⊆ (R i).finsetCells) →
      (∀ i, Disjoint region (R i).finsetCells) → (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, ((C i).cell (last i)).IsNestedIn (R i) ∧ (S i).IsNestedIn ((C i).cell (last i))) →
      (∀ i, if side i then (S i).lower (axis i) = (R i).lower (axis i)
        else (S i).upper (axis i) = (R i).upper (axis i)) →
      (∀ i, ((a * period + gap : ℕ) : ℤ) ≤ (S i).upper (axis i) - (S i).lower (axis i)) →
      (∀ i j, j ≠ axis i → 2 * ((a * period + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * period + period + gap) : ℕ) : ℤ) ≤ (S i).upper j - (S i).lower j) →
      (∀ i, let B := A.cell (mark (.inl i))
        (depth : ℤ) ≤ B.upper (axis i) - B.lower (axis i)) →
      (∀ i, let B := A.cell (mark (.inl i))
        ∀ j ≠ axis i, B.lower j ≤ (S i).lower j ∧ (S i).upper j ≤ B.upper j) →
      (∀ i, let B := A.cell (mark (.inl i))
        ∀ j ≠ axis i, (R i).lower j ≤ B.lower j ∧ B.upper j ≤ (R i).upper j) →
      (∀ i, let B := A.cell (mark (.inl i))
        if side i then B.upper (axis i) = (R i).lower (axis i)
        else B.lower (axis i) = (R i).upper (axis i)) →
      (∀ t, oldCount t ≤ arrayCount) →
      (∀ t p, (old t p).IsNestedIn (A.cell (mark (.inr t)))) →
      (∀ t p j, (minimum : ℤ) ≤ (old t p).upper j - (old t p).lower j ∧
        (old t p).upper j - (old t p).lower j ≤ (arrayBound : ℤ)) →
      (∀ t p, A.HoleClear regularClear (mark (.inr t)) (old t p)) →
      (∀ t, Pairwise fun p q => (old t p).SeparatedBy (old t q) (regularClear : ℤ)) →
      ∀ levels : Fin 3 → Finset ℤ, (∀ j, (levels j).card ≤ count) →
      (∀ v, UsesCuts levels (A.cell v)) →
      (∀ i v, UsesCuts levels ((C i).cell v)) →
      (∀ i v, UsesCuts levels ((_F i).box v)) →
      (∀ i, UsesCuts levels (R i) ∧ UsesCuts levels (S i)) →
      (∀ t p, UsesCuts levels (old t p)) →
      let arrays := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (old t p).finsetCells
      let active := (region \ arrays) ∪ Finset.univ.biUnion (fun i => input i ∪ path i)
      finiteRegionCharge (auxiliaryBarPalette M c d) active = 0 →
      Nonempty (AuxiliaryBasePrimitiveCover M width bound active) := by
  classical
  let H := auxiliaryBarPalette M c d
  let hH := auxiliaryBarPalette_twoAxisCondition M c d hcd
  obtain ⟨D, hD, solve⟩ := hH.exists_positiveHeterogeneousNativeCap_three
  refine ⟨D, hD, fun period hp hMp hDp => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve period hp hDp
  refine ⟨minimum, hMin, fun a ha hMod => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hNFat, hNClear, solve⟩ := solve a ha hMod
  refine ⟨K, nativeFat, nativeClear, hNFat, hNClear, fun N arrayCount arrayBound => ?_⟩
  obtain ⟨regularFat, regularClear, hRFat, hRClear, solve⟩ := solve N arrayCount arrayBound
  refine ⟨regularFat, regularClear, hRFat, hRClear, ?_⟩
  intro gap depth hGap hGap' hDepth count
  let span := 2 * (a * (period : ℕ) + gap) + 2 * gap + K * (a * (period : ℕ) + period + gap)
  let keep := nativeFat + regularFat + regularClear + arrayBound + depth + span + 1
  let bound := (compressedCutAtlasCube period keep count).finsetCells.card
  refine ⟨bound, ?_⟩
  intro region A κ τ _ _ input path C first last F R S axis side mark oldCount old hMark hN hCount hDis hPair
    hFit hOmit hPos hNest hFace hD hW hNormal hTangent hCover hShared hArrayCount hArrayNest hArraySize
    hArrayClear hArraySep levels hLevels hACuts hCCuts hFCuts hRCuts hOldCuts arrays active hZero
  let E (j : Fin 3) := Classical.choice (exists_finiteCutCompression (levels j) period keep (by dsimp [keep]; omega))
  let φ (j : Fin 3) := (E j).stretch
  have hφ (j : Fin 3) : StrictMono (φ j) := (E j).mono
  have hkN : (nativeFat : ℤ) ≤ keep := by dsimp [keep]; omega
  have hkR : (regularFat : ℤ) ≤ keep := by dsimp [keep]; omega
  have hkClear : regularClear ≤ keep := by dsimp [keep]; omega
  have hkDepth : depth ≤ keep := by dsimp [keep]; omega
  have hkSpan : (span : ℤ) ≤ keep := by dsimp [keep]; omega
  have hkArray : (arrayBound : ℤ) ≤ keep := by dsimp [keep]; omega
  have hNF := Int.natCast_pos.mpr hNFat
  have hRF := Int.natCast_pos.mpr hRFat
  let base := Finset.univ.biUnion fun v => (compressCutBox E (A.cell v)).finsetCells
  let inp (i : κ) := Finset.univ.biUnion fun v => (compressCutBox E ((F i).box v)).finsetCells
  let run (i : κ) := Finset.univ.biUnion fun v => (compressCutBox E ((C i).cell v)).finsetCells
  let B : ExteriorFatChart regularFat base := A.compressCuts E hRF hkR hACuts
  let C' (i : κ) : ExteriorFatChart nativeFat (run i) := (C i).compressCuts E hNF hkN (hCCuts i)
  let F' (i : κ) : CohortInputBoxChart nativeFat (inp i) ((C' i).cell (first i)) :=
    (F i).compressCuts E hNF hkN (hFCuts i) (hCCuts i (first i))
  let R' (i : κ) := compressCutBox E (R i)
  let S' (i : κ) := compressCutBox E (S i)
  let hole (t : τ) (p : Fin (oldCount t)) := compressCutBox E (old t p)
  have stretchBase : stretchRegion φ base = region := A.stretch_compressed_chart E hACuts
  have stretchInp (i : κ) : stretchRegion φ (inp i) = input i := (F i).stretch_compressed_input E (hFCuts i)
  have stretchRun (i : κ) : stretchRegion φ (run i) = path i := (C i).stretch_compressed_chart E (hCCuts i)
  have stretchR (i : κ) : stretchRegion φ (R' i).finsetCells = (R i).finsetCells := by
    rw [stretchRegion_box φ hφ, stretched_compressCutBox E _ (hRCuts i).1]
  have stretchBranch (i : κ) : stretchRegion φ (inp i ∪ run i) = input i ∪ path i := by
    rw [stretchRegion_union, stretchInp, stretchRun]
  have hDis' (i : κ) : Disjoint (inp i) (run i) := by
    apply (stretchRegion_disjoint_iff φ hφ _ _).mp
    rw [stretchInp, stretchRun]
    exact hDis i
  have hPair' : Pairwise fun i j => Disjoint (inp i ∪ run i) (inp j ∪ run j) := by
    intro i j hne
    apply (stretchRegion_disjoint_iff φ hφ _ _).mp
    rw [stretchBranch, stretchBranch]
    exact hPair hne
  have hFit' (i : κ) : inp i ∪ run i ⊆ (R' i).finsetCells := by
    apply (stretchRegion_subset_iff φ hφ _ _).mp
    rw [stretchBranch, stretchR]
    exact hFit i
  have hOmit' (i : κ) : Disjoint base (R' i).finsetCells := by
    apply (stretchRegion_disjoint_iff φ hφ _ _).mp
    rw [stretchBase, stretchR]
    exact hOmit i
  have hPos' (i : κ) (j : Fin 3) : (R' i).lower j < (R' i).upper j := by
    have hkeep' : (1 : ℤ) ≤ keep := by dsimp [keep]; omega
    have h := compressCutBox_width_ge E (hRCuts i).1 1 (by decide) hkeep' j (by have := hPos i j; omega)
    change (1 : ℤ) ≤ (R' i).upper j - (R' i).lower j at h
    omega
  have hNest' (i : κ) : ((C' i).cell (last i)).IsNestedIn (R' i) ∧
      (S' i).IsNestedIn ((C' i).cell (last i)) :=
    ⟨compressCutBox_nested E (hCCuts i _) (hRCuts i).1 (hNest i).1,
      compressCutBox_nested E (hRCuts i).2 (hCCuts i _) (hNest i).2⟩
  have hFace' (i : κ) : if side i then (S' i).lower (axis i) = (R' i).lower (axis i)
      else (S' i).upper (axis i) = (R' i).upper (axis i) := by
    have h := hFace i
    cases hs : side i <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢
    all_goals exact congrArg (E (axis i)).compressed h
  have hNeed : ((a * period + gap : ℕ) : ℤ) ≤ keep := by
    have hk := Int.ofNat_le.mpr (hDepth.trans hkDepth)
    exact hk
  have hD' (i : κ) : ((a * period + gap : ℕ) : ℤ) ≤ (S' i).upper (axis i) - (S' i).lower (axis i) :=
    compressCutBox_width_ge E (hRCuts i).2 _ (Int.natCast_nonneg _) hNeed _ (hD i)
  have hSpanCoord (i : κ) (j : Fin 3) (hj : j ≠ axis i) :
      2 * ((a * period + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * period + period + gap) : ℕ) : ℤ) ≤ (S' i).upper j - (S' i).lower j := by
    have hw : (span : ℤ) ≤ (S i).upper j - (S i).lower j := by
      simpa only [span, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hW i j hj
    simpa only [span, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      compressCutBox_width_ge E (hRCuts i).2 span (Int.natCast_nonneg _) hkSpan j hw
  have hNorm (i : κ) := compressCutBox_receiverPlane E (R i) (A.cell (mark (.inl i)))
    (hACuts _) (axis i) (side i) depth hkDepth (hNormal i) (hShared i)
  have hTangent' (i : κ) (j : Fin 3) (hj : j ≠ axis i) :
      (B.cell (mark (.inl i))).lower j ≤ (S' i).lower j ∧ (S' i).upper j ≤ (B.cell (mark (.inl i))).upper j :=
    ⟨((E j).compressed_le_iff (hACuts _ j).1 ((hRCuts i).2 j).1).mpr (hTangent i j hj).1,
      ((E j).compressed_le_iff ((hRCuts i).2 j).2 (hACuts _ j).2).mpr (hTangent i j hj).2⟩
  have hCover' (i : κ) (j : Fin 3) (hj : j ≠ axis i) :
      (R' i).lower j ≤ (B.cell (mark (.inl i))).lower j ∧ (B.cell (mark (.inl i))).upper j ≤ (R' i).upper j :=
    ⟨((E j).compressed_le_iff ((hRCuts i).1 j).1 (hACuts _ j).1).mpr (hCover i j hj).1,
      ((E j).compressed_le_iff (hACuts _ j).2 ((hRCuts i).1 j).2).mpr (hCover i j hj).2⟩
  have hArrayNest' (t : τ) (p : Fin (oldCount t)) : (hole t p).IsNestedIn (B.cell (mark (.inr t))) :=
    compressCutBox_nested E (hOldCuts t p) (hACuts _) (hArrayNest t p)
  have hArraySize' (t : τ) (p : Fin (oldCount t)) (j : Fin 3) :
      (minimum : ℤ) ≤ (hole t p).upper j - (hole t p).lower j ∧
        (hole t p).upper j - (hole t p).lower j ≤ (arrayBound : ℤ) := by
    change (minimum : ℤ) ≤ (compressCutBox E (old t p)).upper j - (compressCutBox E (old t p)).lower j ∧ _
    rw [compressCutBox_width_eq_of_le E (hOldCuts t p) j (hArrayNest t p j).2.1
      ((hArraySize t p j).2.trans hkArray)]
    exact hArraySize t p j
  have hArrayClear' (t : τ) (p : Fin (oldCount t)) : B.HoleClear regularClear (mark (.inr t)) (hole t p) :=
    A.compressCuts_holeClear E hRF hkR hACuts _ _ (hOldCuts t p) regularClear hkClear (hArrayClear t p)
  have hArraySep' (t : τ) : Pairwise fun p q => (hole t p).SeparatedBy (hole t q) (regularClear : ℤ) :=
    fun p q hp => compressCutBox_separated E (hOldCuts t p) (hOldCuts t q)
      (Int.natCast_nonneg _) (Int.ofNat_le.mpr hkClear) (hArraySep t hp)
  let Arr := (t : τ) × Fin (oldCount t)
  let oldBox (s : Arr) := old s.1 s.2
  have hArrays : (Finset.univ : Finset Arr).biUnion (fun s => (oldBox s).finsetCells) = arrays := by
    ext x
    simp only [arrays, Finset.mem_biUnion, Finset.mem_univ, true_and, oldBox]
    exact ⟨fun ⟨⟨t, p⟩, h⟩ => ⟨t, p, h⟩, fun ⟨t, p, h⟩ => ⟨⟨t, p⟩, h⟩⟩
  let arrays' := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (hole t p).finsetCells
  have hArrays' : (Finset.univ : Finset Arr).biUnion (fun s => (compressCutBox E (oldBox s)).finsetCells) = arrays' := by
    ext x
    simp only [arrays', Finset.mem_biUnion, Finset.mem_univ, true_and, oldBox, hole]
    exact ⟨fun ⟨⟨t, p⟩, h⟩ => ⟨t, p, h⟩, fun ⟨t, p, h⟩ => ⟨⟨t, p⟩, h⟩⟩
  have hOldPair : ((Finset.univ : Finset Arr) : Set Arr).PairwiseDisjoint (fun s => (oldBox s).finsetCells) := by
    rintro ⟨t, p⟩ ht ⟨u, q⟩ hu hneq
    by_cases h : t = u
    · subst u
      exact (hArraySep t (fun h => hneq (by cases h; rfl))).disjoint_finsetCells (Int.natCast_nonneg _)
    · have hn : mark (.inr t) ≠ mark (.inr u) := hMark.ne (fun h' => h (Sum.inr.inj h'))
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact Set.disjoint_left.mp (A.disjoint hn)
        (((A.cell (mark (.inr t))).mem_finsetCells_iff x).mp ((hArrayNest t p).finsetCells_subset hx))
        (((A.cell (mark (.inr u))).mem_finsetCells_iff x).mp ((hArrayNest u q).finsetCells_subset hy))
  have hOldInside : ((Finset.univ : Finset Arr).biUnion (fun s => (oldBox s).finsetCells)) ⊆ region := by
    intro x hx
    obtain ⟨⟨t, p⟩, _, hx⟩ := Finset.mem_biUnion.mp hx
    exact A.cell_subset _ ((hArrayNest t p).finsetCells_subset hx)
  have hOldCut (s : Arr) : UsesCuts levels (oldBox s) := hOldCuts s.1 s.2
  have hChargeBase := A.charge_compressCuts_sdiff E hH hp hRF hkR hACuts Finset.univ oldBox
    (fun s _ => hOldCut s) (fun s _ j => (hArrayNest s.1 s.2 j).2.1) hOldPair hOldInside
  change finiteRegionCharge H (base \ _) = finiteRegionCharge H (region \ _) at hChargeBase
  rw [hArrays, hArrays'] at hChargeBase
  have hBranchCharge (i : κ) : finiteRegionCharge H (inp i ∪ run i) = finiteRegionCharge H (input i ∪ path i) := by
    rw [finiteRegionCharge_union _ _ _ (hDis' i), finiteRegionCharge_union _ _ _ (hDis i)]
    exact congrArg₂ (· + ·)
      ((F i).asExteriorChart.charge_compressCuts E hH hp hNF hkN (hFCuts i))
      ((C i).charge_compressCuts E hH hp hNF hkN (hCCuts i))
  have stretchArrays : stretchRegion φ arrays' = arrays := by
    rw [← hArrays', stretch_compressed_cutFamily E Finset.univ oldBox (fun s _ => hOldCut s), hArrays]
  let smaller := (base \ arrays') ∪ Finset.univ.biUnion (fun i => inp i ∪ run i)
  have hReadback : stretchRegion φ smaller = active := by
    rw [show smaller = _ from rfl, stretchRegion_union, stretchRegion_sdiff φ hφ, stretchBase, stretchArrays,
      stretchRegion_biUnion]
    exact congrArg (fun z => (region \ arrays) ∪ z)
      (Finset.biUnion_congr rfl (fun i _ => stretchBranch i))
  have hGlobalDis : Disjoint (region \ arrays) (Finset.univ.biUnion (fun i => input i ∪ path i)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (hOmit i) (Finset.mem_sdiff.mp hx).1 (hFit i hi)
  have hLocalDis : Disjoint (base \ arrays') (Finset.univ.biUnion (fun i => inp i ∪ run i)) := by
    apply (stretchRegion_disjoint_iff φ hφ _ _).mp
    rw [stretchRegion_sdiff φ hφ, stretchBase, stretchArrays, stretchRegion_biUnion]
    have he := Finset.biUnion_congr (rfl : (Finset.univ : Finset κ) = _) (fun i _ => stretchBranch i)
    rw [he]
    exact hGlobalDis
  have hBranchTotal : finiteRegionCharge H (Finset.univ.biUnion (fun i => inp i ∪ run i)) =
      finiteRegionCharge H (Finset.univ.biUnion (fun i => input i ∪ path i)) := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion (fun _ _ _ _ h => hPair' h), Finset.sum_biUnion (fun _ _ _ _ h => hPair h)]
    exact Finset.sum_congr rfl (fun i _ => hBranchCharge i)
  have hZero' : finiteRegionCharge H smaller = 0 := by
    change finiteRegionCharge H ((base \ arrays') ∪ _) = 0
    rw [finiteRegionCharge_union _ _ _ hLocalDis, hChargeBase, hBranchTotal, ← finiteRegionCharge_union _ _ _ hGlobalDis]
    exact hZero
  have hSmall : FiniteRegionTiling H smaller :=
    solve gap depth hGap hGap' hDepth B inp run C' first last F' R' S' axis side mark oldCount hole hMark hN
      hCount hDis' hPair' hFit' hOmit' hPos' hNest' hFace' hD' hSpanCoord
      (fun i => ⟨(hNorm i).1, (hNorm i).2.1⟩) hTangent' hCover' (fun i => (hNorm i).2.2)
      hArrayCount hArrayNest' hArraySize' hArrayClear' hArraySep' hZero'
  have hSmallBounds : smaller ⊆ (compressedCutAtlasCube period keep count).finsetCells := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx).1
      exact compressCutBox_subset_atlasCube E _ (hACuts v) count hLevels hv
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      exact compressCutBox_subset_atlasCube E (R i) (hRCuts i).1 count hLevels (hFit' i hi)
  obtain ⟨W⟩ := exists_auxiliaryPrimitiveCover_of_compressedTiling M c d period E width hc hd hMp smaller
    hSmallBounds hSmall
  exact ⟨W.castRegion hReadback⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_uniformAuxiliaryCover_of_heterogeneousNativeCap_p2mProof_f8e4e30760a1 := @ContinuousRectangleTilings.exists_uniformAuxiliaryCover_of_heterogeneousNativeCap_p2mProof_f8e4e30760a1
