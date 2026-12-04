-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_lower_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:44:42.199281+00:00
-- url     : https://prove2.me/submissions/18d9e18e-0777-4c27-b54b-c8802835c5b2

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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_67.hex_58.Def_RectangleTilingsContractionFreeRunFrames
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_0c.hex_e1.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_upper_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance

/-! Turn stationary collar exports inward without moving their long supports. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.SeparatedBy.reflect_same {d : ℕ} {A B : HalfOpenLatticeBox d} {gap : ℤ}
    (h : A.SeparatedBy B gap) (axis : Fin d) (c : ℤ) :
    (A.reflect axis c).SeparatedBy (B.reflect axis c) gap := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, ?_⟩
  by_cases he : j = axis
  · subst j
    simp only [HalfOpenLatticeBox.reflect, Function.update_self]
    rcases hj with h₁ | h₂
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  · simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne he] using hj



open StationaryColumnCollar ProjectedArray



end ContinuousRectangleTilings

end

/-! Weaken geometric thresholds and reflect literal directional holes. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings







/-- The designated normal classification remains fixed under reflection. -/
theorem DirectionalHoleAdmissible.reflect {A B : HalfOpenLatticeBox 4} {movie : Fin 4}
    {M g₀ bound G : ℕ} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible A B movie M g₀ bound G kind) (axis : Fin 4) (c : ℤ) :
    DirectionalHoleAdmissible (A.reflect axis c) (B.reflect axis c) movie M g₀ bound G kind := by
  refine ⟨h.nested.axisReflect axis c, fun j => by rw [HalfOpenLatticeBox.reflect_width_eq]; exact h.minimum_width j,
    ?_, ?_⟩
  · cases kind with
    | bounded =>
      intro j
      rw [HalfOpenLatticeBox.reflect_width_eq]
      exact h.side_condition j
    | movieLong =>
      intro j hj
      rw [HalfOpenLatticeBox.reflect_width_eq]
      exact h.side_condition j hj
    | baseRun j hj =>
      refine ⟨by rw [HalfOpenLatticeBox.reflect_width_eq]; exact h.side_condition.1, ?_⟩
      intro k hk
      rw [HalfOpenLatticeBox.reflect_width_eq]
      exact h.side_condition.2 k hk
  · intro j
    have hb := h.boundary_gaps j
    by_cases he : j = axis
    · subst j
      simp only [HalfOpenLatticeBox.reflect, Function.update_self]
      exact ⟨hb.2.imp (fun hh => by omega) (fun hh => by omega),
        hb.1.imp (fun hh => by omega) (fun hh => by omega)⟩
    · simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne he] using hb



end ContinuousRectangleTilings

end

/-! Long physical runs adjoining the final cap emit inward. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

/-- The lower-facing wrapper can include the actual final cap and its
adjoining event band. It leaves the original long run unchanged. -/
theorem TwoAxisCondition.exists_lower_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance_p2mProof_49035d4e7718 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      threshold ≤ (M : ℕ) → ∀ floor : ℕ, ∃ minimum a K : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ minimum ≤ a ∧
      ∀ gapFloor : ℕ, ∃ padding : ℕ,
      ∀ basePadding margin bound clearance : ℕ, padding ≤ basePadding →
      basePadding + (M : ℕ) + margin ≤ clearance →
      ∀ (ambient hole : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible ambient hole movie (M : ℕ) minimum bound clearance (.baseRun normal hne) →
      (∀ j ≠ normal, j ≠ movie → (bound : ℤ) < ambient.upper j - ambient.lower j) →
      ∀ (start finish : ℤ),
      ambient.lower movie ≤ start →
      start + (padding : ℤ) ≤ hole.lower movie →
      (finish = hole.upper movie ∨ hole.upper movie + (padding : ℤ) ≤ finish) →
      finish ≤ ambient.upper movie →
      ∃ (wrapper : HalfOpenLatticeBox 4) (r : ℕ) (ports : Fin r → HalfOpenLatticeBox 4),
        let reserved := (Finset.univ : Finset (Fin r)).biUnion (fun p => (ports p).finsetCells)
        wrapper.IsNestedIn ambient ∧ hole.IsNestedIn wrapper ∧
        wrapper.lower movie = start ∧ wrapper.upper movie = finish ∧
        wrapper.lower normal = hole.lower normal ∧ wrapper.upper normal = hole.upper normal ∧
        (∀ j ≠ movie, (M : ℤ) ∣ wrapper.upper j - wrapper.lower j) ∧
        (∀ j ≠ movie, j ≠ normal → wrapper.upper j - wrapper.lower j ≤
          ((bound + 2 * basePadding + (M : ℕ) : ℕ) : ℤ)) ∧
        r ≤ K ∧
        (∀ p, (ports p).lower normal = hole.lower normal ∧ (ports p).upper normal = hole.upper normal ∧
          (ports p).lower movie = start ∧ ∀ j ≠ normal, (a : ℤ) ≤ (ports p).upper j - (ports p).lower j) ∧
        (∀ p j, j ≠ normal → (ports p).upper j - (ports p).lower j ≤
          2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
        (Pairwise fun p q => (ports p).SeparatedBy (ports q) (gapFloor : ℤ)) ∧
        (∀ p j, j ≠ normal → j ≠ movie →
          (gapFloor : ℤ) ≤ (ports p).lower j - ambient.lower j ∧
          (gapFloor : ℤ) ≤ ambient.upper j - (ports p).upper j) ∧
        (∀ p q j, j ≠ normal → j ≠ movie →
          (ports p).upper j - (ports q).lower j ≤ (padding : ℤ)) ∧
        Pairwise (fun p q => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
        Disjoint hole.finsetCells reserved ∧ hole.finsetCells ∪ reserved ⊆ wrapper.finsetCells ∧
        FiniteRegionTiling P (wrapper.finsetCells \ (hole.finsetCells ∪ reserved)) := by
  obtain ⟨threshold, hThreshold, compile⟩ := hP.exists_upper_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance movie normal hne
  refine ⟨threshold, hThreshold, fun M hM hLarge floor => ?_⟩
  obtain ⟨minimum, a, K, hMin, hFloor, hA, compile⟩ := compile M hM hLarge floor
  refine ⟨minimum, a, K, hMin, hFloor, hA, fun gapFloor => ?_⟩
  obtain ⟨padding, compile⟩ := compile gapFloor
  refine ⟨padding, ?_⟩
  intro basePadding margin bound clearance hBP hG ambient hole hGeom hWide start finish hStart hFront hBack hFinish
  let c := start + finish
  let A := ambient.reflect movie c
  let F := hole.reflect movie c
  have hLoOf (B : HalfOpenLatticeBox 4) : (B.reflect movie c).lower movie = c - B.upper movie := Function.update_self _ _ _
  have hHiOf (B : HalfOpenLatticeBox 4) : (B.reflect movie c).upper movie = c - B.lower movie := Function.update_self _ _ _
  have hWideA (j : Fin 4) (hj : j ≠ normal) (hj' : j ≠ movie) :
      (bound : ℤ) < A.upper j - A.lower j := by
    change (bound : ℤ) < (ambient.reflect movie c).upper j - (ambient.reflect movie c).lower j
    rw [ambient.reflect_width_eq movie c j]
    exact hWide j hj hj'
  have hStartA : A.lower movie ≤ start := by
    change (ambient.reflect movie c).lower movie ≤ start
    rw [hLoOf]
    dsimp only [c]
    omega
  have hStartF : start = F.lower movie ∨ start + (padding : ℤ) ≤ F.lower movie := by
    change start = (hole.reflect movie c).lower movie ∨ start + (padding : ℤ) ≤ (hole.reflect movie c).lower movie
    rw [hLoOf]
    dsimp only [c]
    exact hBack.imp (fun h => by omega) (fun h => by omega)
  have hEndF : F.upper movie + (padding : ℤ) ≤ finish := by
    change (hole.reflect movie c).upper movie + (padding : ℤ) ≤ finish
    rw [hHiOf]
    dsimp only [c]
    omega
  have hEndA : finish ≤ A.upper movie := by
    change finish ≤ (ambient.reflect movie c).upper movie
    rw [hHiOf]
    dsimp only [c]
    omega
  obtain ⟨W, r, raw, hW, hF, hLo, hHi, hNLo, hNHi, hPeriod, hBound, hr, hPorts, hPortBound, hProtected, hWall, hSpread,
    hPair, hSep, hSub, hFill⟩ :=
    compile basePadding margin bound clearance hBP hG A F (hGeom.reflect movie c)
      hWideA start finish hStartA hStartF hEndF hEndA
  let wrapper := W.reflect movie c
  let ports (p : Fin r) := (raw p).reflect movie c
  let old := Finset.univ.biUnion fun p => (raw p).finsetCells
  let new := Finset.univ.biUnion fun p => (ports p).finsetCells
  have hAmbient : A.reflect movie c = ambient := HalfOpenLatticeBox.axisReflection_involutive movie c ambient
  have hHole : F.reflect movie c = hole := HalfOpenLatticeBox.axisReflection_involutive movie c hole
  have hRead : reflectRegion movie c old = new := reflectRegion_biUnion_boxes _ _ _ _
  have hRawHole : reflectRegion movie c F.finsetCells = hole.finsetCells := by rw [reflectRegion_box, hHole]
  have hRawWrapper : reflectRegion movie c W.finsetCells = wrapper.finsetCells := reflectRegion_box _ _ _
  have hAt (B : HalfOpenLatticeBox 4) : (B.reflect movie c).lower normal = B.lower normal ∧
      (B.reflect movie c).upper normal = B.upper normal := by
    simp only [HalfOpenLatticeBox.reflect, Function.update_of_ne hne, and_self]
  refine ⟨wrapper, r, ports, ?_, ?_, ?_, ?_, (hAt W).1.trans (hNLo.trans (hAt hole).1),
    (hAt W).2.trans (hNHi.trans (hAt hole).2), ?_, ?_, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hW.axisReflect movie c
    rw [hAmbient] at h
    exact h
  · have h := hF.axisReflect movie c
    rw [hHole] at h
    exact h
  · change (W.reflect movie c).lower movie = start
    rw [hLoOf, hHi]
    dsimp only [c]
    omega
  · change (W.reflect movie c).upper movie = finish
    rw [hHiOf, hLo]
    dsimp only [c]
    omega
  · intro j hj
    exact (W.reflect_width_eq movie c j).symm ▸ hPeriod j hj
  · intro j hj hm
    exact (W.reflect_width_eq movie c j).symm ▸ hBound j hj hm
  · intro p
    obtain ⟨hl, hh, hTop, hSide⟩ := hPorts p
    refine ⟨(hAt (raw p)).1.trans (hl.trans (hAt hole).1), (hAt (raw p)).2.trans (hh.trans (hAt hole).2), ?_,
      fun j hj => ((raw p).reflect_width_eq movie c j).symm ▸ hSide j hj⟩
    change ((raw p).reflect movie c).lower movie = start
    rw [hLoOf, hTop]
    dsimp only [c]
    omega
  · intro p j hj
    change ((raw p).reflect movie c).upper j - ((raw p).reflect movie c).lower j ≤
      2 * ((a * (M : ℕ) : ℕ) : ℤ)
    rw [(raw p).reflect_width_eq]
    exact hPortBound p j hj
  · intro p q hpq
    exact (hProtected hpq).reflect_same movie c
  · intro p j hn hm
    change (gapFloor : ℤ) ≤ ((raw p).reflect movie c).lower j - ambient.lower j ∧
      (gapFloor : ℤ) ≤ ambient.upper j - ((raw p).reflect movie c).upper j
    have h := hWall p j hn hm
    dsimp only [A] at h
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne hm] using h
  · intro p q j hn hm
    change ((raw p).reflect movie c).upper j - ((raw q).reflect movie c).lower j ≤ (padding : ℤ)
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne hm] using hSpread p q j hn hm
  · intro p q hn
    apply Finset.disjoint_left.mpr
    intro u hu hv
    change u ∈ ((raw p).reflect movie c).finsetCells at hu
    change u ∈ ((raw q).reflect movie c).finsetCells at hv
    rw [← reflectRegion_box, mem_reflectRegion] at hu hv
    exact Finset.disjoint_left.mp (hPair hn) hu hv
  · change Disjoint hole.finsetCells new
    rw [← hRawHole, ← hRead]
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact Finset.disjoint_left.mp hSep ((mem_reflectRegion _ _ _ _).mp hv) ((mem_reflectRegion _ _ _ _).mp hw)
  · change hole.finsetCells ∪ new ⊆ wrapper.finsetCells
    rw [← hRawHole, ← hRead, ← reflectRegion_union, ← hRawWrapper]
    intro v hv
    exact (mem_reflectRegion _ _ _ _).mpr (hSub ((mem_reflectRegion _ _ _ _).mp hv))
  · have h := hFill.reflect movie c
    change FiniteRegionTiling P (reflectRegion movie c (W.finsetCells \ (F.finsetCells ∪ old))) at h
    rw [reflectRegion_sdiff, reflectRegion_union, hRawWrapper, hRawHole, hRead] at h
    exact h





end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_lower_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance_p2mProof_49035d4e7718 := @ContinuousRectangleTilings.TwoAxisCondition.exists_lower_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance_p2mProof_49035d4e7718
