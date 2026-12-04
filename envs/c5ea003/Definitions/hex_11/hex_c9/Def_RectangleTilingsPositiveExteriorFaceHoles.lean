-- Prove2me | Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
-- name    : RectangleTilingsPositiveExteriorFaceHoles
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:58:32.193747+00:00
-- url     : https://prove2.me/theorems/11c9f3f5-9b56-517d-9020-d54bc4a075ea
-- title:
--   RectangleTilingsPositiveExteriorFaceHoles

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
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_c8.hex_38.Def_RectangleTilingsFatComplexAssembly

/-! A connected exterior chart with bounded literal holes pinned to closed faces. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

/-- A face is closed in a chart if it has no adjacent chart cell on
that side. The orientation is relative to the marked cell. -/
def ExteriorFatChart.closedFace {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (v : Fin A.count) (j : Fin 3) (upper : Bool) : Prop :=
  ∀ w, FatRectangularFaceAdjacent fat (A.cell v) (A.cell w) →
    if upper then (A.cell v).upper j ≠ (A.cell w).lower j
    else (A.cell v).lower j ≠ (A.cell w).upper j

/-- A hole may touch a cell boundary exactly when that side will
carry no routing strip. Every other side has clearance `D`. -/
def ExteriorFatChart.HoleClear {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (D : ℕ) (v : Fin A.count)
    (B : HalfOpenLatticeBox 3) : Prop :=
  ∀ j,
    ((B.lower j = (A.cell v).lower j ∧ A.closedFace v j false) ∨
      (D : ℤ) ≤ B.lower j - (A.cell v).lower j) ∧
    ((B.upper j = (A.cell v).upper j ∧ A.closedFace v j true) ∨
      (D : ℤ) ≤ (A.cell v).upper j - B.upper j)

theorem ExteriorFatChart.hole_disjoint_frame {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) {u v : Fin A.count} (huv : u ≠ v)
    (hAdj : FatRectangularFaceAdjacent fat (A.cell u) (A.cell v))
    {D : ℕ} (W : OrientedFatFaceFrame A.cell D u v) {B : HalfOpenLatticeBox 3}
    (hB : B.IsNestedIn (A.cell u)) (hClear : A.HoleClear D u B) :
    Disjoint W.frame.box.finsetCells B.finsetCells := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hx' := (W.frame.box.mem_finsetCells_iff x).mp hx
  have hy' := (B.mem_finsetCells_iff x).mp hy
  have hu : W.frame.owner x = u := by
    by_contra hn
    exact Set.disjoint_left.mp (A.disjoint hn) (W.frame.owner_mem hx')
      ((A.cell u).mem_finsetCells_iff x |>.mp (hB.finsetCells_subset hy))
  rw [FatFaceFrame.owner] at hu
  have hCase := hClear W.frame.axis
  by_cases hs : x W.frame.axis < W.frame.level
  · rw [if_pos hs] at hu
    have hv := ((W.key_pair W.frame.upperCell).mp (Or.inr rfl)).resolve_left (by
      intro h
      rcases W.incident with hl | hr
      · exact huv (h.symm.trans hl.2)
      · exact huv (hu.symm.trans hr.1))
    have hnormal := W.frame.owner_normal_lower hx' hs
    rw [FatFaceFrame.owner, if_pos hs, hu] at hnormal
    rcases hCase.2 with hClosed | hGap
    · have hEqual : (A.cell u).upper W.frame.axis = (A.cell v).lower W.frame.axis := by
        calc
          _ = (A.cell W.frame.lowerCell).upper W.frame.axis := congrArg (fun w => (A.cell w).upper _) hu.symm
          _ = (A.cell W.frame.upperCell).lower W.frame.axis := W.frame.lowerFace.trans W.frame.upperFace.symm
          _ = _ := congrArg (fun w => (A.cell w).lower _) hv
      exact (hClosed.2 v hAdj) hEqual
    · have h := (hy' W.frame.axis).2
      omega
  · rw [if_neg hs] at hu
    have hv := ((W.key_pair W.frame.lowerCell).mp (Or.inl rfl)).resolve_left (by
      intro h
      rcases W.incident with hl | hr
      · exact huv (hu.symm.trans hl.2)
      · exact huv (h.symm.trans hr.1))
    have hnormal := W.frame.owner_normal_upper hx' hs
    rw [FatFaceFrame.owner, if_neg hs, hu] at hnormal
    rcases hCase.1 with hClosed | hGap
    · have hEqual : (A.cell u).lower W.frame.axis = (A.cell v).upper W.frame.axis := by
        calc
          _ = (A.cell W.frame.upperCell).lower W.frame.axis := congrArg (fun w => (A.cell w).lower _) hu.symm
          _ = (A.cell W.frame.lowerCell).upper W.frame.axis := W.frame.upperFace.trans W.frame.lowerFace.symm
          _ = _ := congrArg (fun w => (A.cell w).upper _) hv
      exact (hClosed.2 v hAdj) hEqual
    · have h := (hy' W.frame.axis).1
      omega

/-- Fill the literal punctured chart using clearance at only those
cell faces that can actually host a routing strip. The old-hole
geometry supplies no auxiliary frames or local tilings. -/
theorem TwoAxisCondition.exists_positiveExteriorFatChart_faceHoles_three_periodBound
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧
      ∀ (N oldCount oldBound : ℕ), ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
        (n : Fin A.count → ℕ) (H : ∀ v, Fin (n v) → HalfOpenLatticeBox 3),
      A.count ≤ N → (∀ v, n v ≤ oldCount) →
      (∀ v p, (H v p).IsNestedIn (A.cell v)) →
      (∀ v p j, (minimum : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
        (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) →
      (∀ v p, A.HoleClear clearance v (H v p)) →
      (∀ v, Pairwise fun p q => (H v p).SeparatedBy (H v q) (clearance : ℤ)) →
      let U := region \ Finset.univ.biUnion (fun v => Finset.univ.biUnion fun p => (H v p).finsetCells)
      finiteRegionCharge P U = 0 → FiniteRegionTiling P U := by
  classical
  obtain ⟨D, hD, fill⟩ := hP.exists_routedFatComplex_physicalHole_fill_three_withFloors_periodBound
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, hMinimumPeriod, fill⟩ := fill M hM hDM
  let a := 1 + (M : ℕ) * minimum
  have ha : minimum ≤ a := by
    have h := Nat.mul_le_mul_right minimum M.pos
    change 1 * minimum ≤ (M : ℕ) * minimum at h
    rw [one_mul] at h
    exact h.trans (Nat.le_add_left _ _)
  have hA : 0 < a := by dsimp only [a]; omega
  have hAM : Nat.ModEq (M : ℕ) a 1 := by
    change (1 + (M : ℕ) * minimum) % (M : ℕ) = 1 % (M : ℕ)
    rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]
  refine ⟨minimum, hMin, hMinimumPeriod, ?_⟩
  intro N oldCount oldBound
  let C := puncturedBoxChargeCatalogueThree P M oldCount
  obtain ⟨K, gap, room, _, fill⟩ := fill a ha hAM N oldCount oldBound C 0
  let depth := a * (M : ℕ) + gap
  let span := 2 * gap + K * (a * (M : ℕ) + M + gap)
  let fat := room + 2 * depth + span + 1
  have hDepth : 0 < depth := (Nat.mul_pos hA M.pos).trans_le (Nat.le_add_right _ _)
  have hFatRoom : (room : ℤ) ≤ (fat : ℤ) := by dsimp only [fat]; omega
  have hFatDepth : (depth : ℤ) ≤ (fat : ℤ) := by dsimp only [fat]; omega
  have hGap : (gap : ℤ) ≤ (depth : ℤ) := by dsimp only [depth]; omega
  refine ⟨fat, depth, by dsimp only [fat]; omega, hDepth, ?_⟩
  intro region A n H hN hCount hNest hThickness hClear hSep U hZero
  let I := Σ v : Fin A.count, Fin (n v)
  let old (v : Fin A.count) : Finset I := Finset.univ.map
    ⟨fun p => ⟨v, p⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
  let box (_ : Fin A.count) (p : I) := H p.1 p.2
  let hole (v : Fin A.count) := Finset.univ.biUnion fun p => (H v p).finsetCells
  let adj (u v : Fin A.count) := FatRectangularFaceAdjacent fat (A.cell u) (A.cell v)
  have hOld (v : Fin A.count) (p : I) (hp : p ∈ old v) :
      ∃ q : Fin (n v), p = ⟨v, q⟩ := by
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
    exact ⟨q, rfl⟩
  have hHoles (v : Fin A.count) :
      (old v).biUnion (fun p => (box v p).finsetCells) = hole v := by
    ext x
    simp only [hole, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, hx⟩
      obtain ⟨q, rfl⟩ := hOld v p hp
      exact ⟨q, hx⟩
    · rintro ⟨q, hx⟩
      exact ⟨⟨v, q⟩, Finset.mem_map.mpr ⟨q, Finset.mem_univ _, rfl⟩, hx⟩
  have hRegion : (Finset.univ.biUnion fun v => (A.cell v).finsetCells \
      (old v).biUnion (fun p => (box v p).finsetCells)) = U := by
    rw [show U = region \ Finset.univ.biUnion hole from rfl]
    ext x
    have hMem : x ∈ region ↔ ∃ v, x ∈ (A.cell v).finsetCells :=
      (congrArg (fun T : Finset (Site 3) => x ∈ T) A.cover).symm.to_iff.trans
        (by simp only [Finset.mem_biUnion, Finset.mem_univ, true_and])
    simp only [hHoles, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
    rw [hMem]
    constructor
    · rintro ⟨v, hx, hNo⟩
      refine ⟨⟨v, hx⟩, ?_⟩
      rintro ⟨w, hw⟩
      obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hw
      have he : v = w := by
        by_contra hn
        exact Set.disjoint_left.mp (A.disjoint hn) (((A.cell v).mem_finsetCells_iff x).mp hx)
          (((A.cell w).mem_finsetCells_iff x).mp ((hNest w p).finsetCells_subset hp))
      subst w
      exact hNo hw
    · rintro ⟨⟨v, hx⟩, hNo⟩
      exact ⟨v, hx, fun h => hNo ⟨v, h⟩⟩
  have hCharge (v : Fin A.count) : finiteRegionCharge P ((A.cell v).finsetCells \
      (old v).biUnion (fun p => (box v p).finsetCells)) ∈ C := by
    rw [hHoles]
    refine hP.puncturedBox_charge_mem_catalogue_three M M.pos hM (hCount v) (A.cell v) (H v)
      (fun p _ q _ hpq => (hSep v hpq).disjoint_finsetCells (Int.natCast_nonneg depth))
      (fun p => (hNest v p).finsetCells_subset)
  have make (u v : Fin A.count) (h : adj u v) :=
    exists_orientedFatFaceFrame_of_contact A.cell depth fat h
      (fun j => ⟨hFatDepth.trans (A.width u j), hFatDepth.trans (A.width v j)⟩)
  let F (u v : Fin A.count) (_ : u < v) (h : adj u v) := Classical.choose (make u v h)
  have hFrame (u v : Fin A.count) (huv : u < v) (h : adj u v) (j : Fin 3)
      (hj : j ≠ (F u v huv h).frame.axis) :
      2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
        (F u v huv h).frame.box.upper j - (F u v huv h).frame.box.lower j := by
    have hWidth := Classical.choose_spec (make u v h) j hj
    have hSpan : 2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) = (span : ℤ) := by
      simp only [span, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hSpan]
    have hEnough : (span : ℤ) ≤ (fat : ℤ) - 2 * (depth : ℤ) := by
      dsimp only [fat]
      push_cast
      omega
    exact hEnough.trans hWidth
  have hAvoid (u v : Fin A.count) (huv : u < v) (h : adj u v) :
      Disjoint (F u v huv h).frame.box.finsetCells
        ((old u).biUnion (fun p => (box u p).finsetCells) ∪
          (old v).biUnion (fun p => (box v p).finsetCells)) := by
    rw [hHoles, hHoles]
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hy
      exact Finset.disjoint_left.mp
        (A.hole_disjoint_frame huv.ne h (F u v huv h) (hNest u p) (hClear u p)) hx hp
    · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hy
      let W : OrientedFatFaceFrame A.cell depth v u :=
        ⟨(F u v huv h).frame, (F u v huv h).incident.symm⟩
      exact Finset.disjoint_left.mp
        (A.hole_disjoint_frame huv.ne.symm (fatRectangularFaceAdjacent_symm fat h) W
          (hNest v p) (hClear v p)) hx hp
  rw [← hRegion] at hZero ⊢
  have hOldCount (v : Fin A.count) : (old v).card ≤ oldCount := by
    simpa only [old, Finset.card_map, Finset.card_univ, Fintype.card_fin] using hCount v
  refine fill A.cell old box (by simpa only [Fintype.card_fin] using hN) A.disjoint
    (fun v j => hFatRoom.trans (A.width v j)) hOldCount ?_ ?_ ?_ ?_
    adj A.root (fun _ _ h => fatRectangularFaceAdjacent_symm fat h)
    A.connected hCharge hZero F hFrame hAvoid
  · intro v p hp
    obtain ⟨q, rfl⟩ := hOld v p hp
    exact hNest v q
  · intro v p hp j
    obtain ⟨q, rfl⟩ := hOld v p hp
    exact hThickness v q j
  · intro v p hp j
    obtain ⟨q, rfl⟩ := hOld v p hp
    exact ⟨(hClear v q j).1.imp And.left (hGap.trans ·),
      (hClear v q j).2.imp And.left (hGap.trans ·)⟩
  · intro v p hp q hq hpq
    obtain ⟨p, rfl⟩ := hOld v p hp
    obtain ⟨q, rfl⟩ := hOld v q hq
    obtain ⟨j, hj⟩ := hSep v (fun he => hpq (congrArg (fun r : Fin (n v) => (⟨v, r⟩ : I)) he))
    exact ⟨j, hj.imp (fun h => by dsimp [box] at *; omega) (fun h => by dsimp [box] at *; omega)⟩

theorem TwoAxisCondition.exists_positiveExteriorFatChart_faceHoles_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (N oldCount oldBound : ℕ), ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
        (n : Fin A.count → ℕ) (H : ∀ v, Fin (n v) → HalfOpenLatticeBox 3),
      A.count ≤ N → (∀ v, n v ≤ oldCount) →
      (∀ v p, (H v p).IsNestedIn (A.cell v)) →
      (∀ v p j, (minimum : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
        (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) →
      (∀ v p, A.HoleClear clearance v (H v p)) →
      (∀ v, Pairwise fun p q => (H v p).SeparatedBy (H v q) (clearance : ℤ)) →
      let U := region \ Finset.univ.biUnion (fun v => Finset.univ.biUnion fun p => (H v p).finsetCells)
      finiteRegionCharge P U = 0 → FiniteRegionTiling P U :=
  (hP.exists_positiveExteriorFatChart_faceHoles_three_periodBound).imp fun _ h =>
    And.intro h.1 (fun M hM hDM =>
      (h.2 M hM hDM).imp fun _ hm => And.intro hm.1 hm.2.2)

end ContinuousRectangleTilings


