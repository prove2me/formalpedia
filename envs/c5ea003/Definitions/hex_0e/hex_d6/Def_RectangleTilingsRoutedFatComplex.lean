-- Prove2me | Definitions.hex_0e.hex_d6.Def_RectangleTilingsRoutedFatComplex
-- name    : RectangleTilingsRoutedFatComplex
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:23:48.154774+00:00
-- url     : https://prove2.me/theorems/0ed60693-dd87-50f6-8b6d-566457928988
-- title:
--   RectangleTilingsRoutedFatComplex

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_c8.hex_38.Def_RectangleTilingsFatComplexAssembly
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Simultaneous positive routing and exact fragment charges in a fat complex. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators


/-- An actual directed packet can have a different capacity at each
interface. Its positive assembly uses the same literal frames and holes. -/
theorem positive_fatComplexTransfers_of_packets {P : Finset (Box 3)} {M a : ℕ}
    (hMpos : 0 < M) (ha : 0 < a) {V : Type} [LinearOrder V]
    (cell : V → HalfOpenLatticeBox 3) (hole : V → Finset (Site 3))
    (f : V → V → RectangleChargeRing P)
    (hcell : Pairwise fun v w => Disjoint (cell v).cells (cell w).cells)
    (hwidth : ∀ v k, 2 * ((a * M : ℕ) : ℤ) ≤ (cell v).upper k - (cell v).lower k)
    (hf : ∀ u v, f u v ≠ 0 → u < v)
    (W : ∀ e : V × V, f e.1 e.2 ≠ 0 → OrientedFatFaceFrame cell (a * M) e.1 e.2)
    (gap : ℕ) (capacity : V × V → ℕ)
    (packet : ∀ e h, DirectedFacePacket (M := M) (a := a) (K := capacity e) P (W e h) (f e.1 e.2) gap)
    (hclear : ∀ e h, Disjoint (W e h).frame.box.finsetCells (hole e.1 ∪ hole e.2)) :
    ∃ A : V × V → Finset (Site 3),
      (Pairwise fun e e' => Disjoint (A e) (A e')) ∧
      (∀ e, A e ⊆ ((cell e.1).finsetCells \ hole e.1) ∪ ((cell e.2).finsetCells \ hole e.2)) ∧
      (∀ e, FiniteRegionTiling P (A e)) ∧
      (∀ e v, finiteRegionCharge P (((cell v).finsetCells \ hole v) ∩ A e) =
        (if v = e.2 then f e.1 e.2 else 0) - (if v = e.1 then f e.1 e.2 else 0)) ∧
      (∀ e h, ∃ T : DirectedFacePacket (M := M) (a := a) (K := capacity e) P (W e h) (f e.1 e.2) gap,
        A e = T.region) ∧
      (∀ e, f e.1 e.2 = 0 → A e = ∅) := by
  classical
  let A (e : V × V) : Finset (Site 3) :=
    if h : f e.1 e.2 ≠ 0 then (packet e h).region else ∅
  have readActive (e : V × V) (h : f e.1 e.2 ≠ 0) :
      A e = (packet e h).region := dif_pos h
  have readInactive (e : V × V) (h : f e.1 e.2 = 0) : A e = ∅ :=
    dif_neg (not_not_intro h)
  have avoidHoles (e : V × V) (h : f e.1 e.2 ≠ 0) {u : Site 3}
      (hu : u ∈ (packet e h).region) : u ∉ hole e.1 ∧ u ∉ hole e.2 := by
    have hnot := Finset.disjoint_left.mp (hclear e h) ((packet e h).inside hu)
    exact ⟨fun hl => hnot (Finset.mem_union_left _ hl),
      fun hr => hnot (Finset.mem_union_right _ hr)⟩
  refine ⟨A, ?_, ?_, ?_, ?_, (fun e h => ⟨packet e h, readActive e h⟩), readInactive⟩
  · intro e e' hne
    rcases eq_or_ne (f e.1 e.2) 0 with h | h
    · rw [readInactive e h]
      simp
    rcases eq_or_ne (f e'.1 e'.2) 0 with h' | h'
    · rw [readInactive e' h']
      simp
    rw [readActive e h, readActive e' h']
    have hd := (W e h).disjoint_of_ordered_ne (W e' h') (Nat.mul_pos ha hMpos) hwidth hcell
      (hf e.1 e.2 h) (hf e'.1 e'.2 h') hne
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Set.disjoint_left.mp hd
      (((W e h).frame.box.mem_finsetCells_iff u).mp ((packet e h).inside hu))
      (((W e' h').frame.box.mem_finsetCells_iff u).mp ((packet e' h').inside hv))
  · intro e
    rcases eq_or_ne (f e.1 e.2) 0 with h | h
    · rw [readInactive e h]
      exact Finset.empty_subset _
    rw [readActive e h]
    intro u hu
    obtain ⟨h₁, h₂⟩ := avoidHoles e h hu
    rcases Finset.mem_union.mp ((packet e h).incident hu) with hu | hu
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, h₁⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, h₂⟩)
  · intro e
    rcases eq_or_ne (f e.1 e.2) 0 with h | h
    · rw [readInactive e h]
      exact FiniteRegionTiling.empty P
    rw [readActive e h]
    exact (packet e h).positive
  · intro e v
    rcases eq_or_ne (f e.1 e.2) 0 with h | h
    · rw [readInactive e h]
      simp [h, finiteRegionCharge]
    rw [readActive e h]
    have ordered := hf e.1 e.2 h
    let U := (packet e h).region
    change finiteRegionCharge P (((cell v).finsetCells \ hole v) ∩ U) = _
    rcases eq_or_ne v e.1 with rfl | hv₁
    · have he : ((cell e.1).finsetCells \ hole e.1) ∩ U = (cell e.1).finsetCells ∩ U := by
        ext u
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun hu => ⟨hu.1.1, hu.2⟩, fun hu => ⟨⟨hu.1, (avoidHoles e h hu.2).1⟩, hu.2⟩⟩
      rw [he, show finiteRegionCharge P ((cell e.1).finsetCells ∩ U) = -f e.1 e.2
        from (packet e h).sourceCharge]
      simp [ordered.ne]
    rcases eq_or_ne v e.2 with rfl | hv₂
    · have he : ((cell e.2).finsetCells \ hole e.2) ∩ U = (cell e.2).finsetCells ∩ U := by
        ext u
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun hu => ⟨hu.1.1, hu.2⟩, fun hu => ⟨⟨hu.1, (avoidHoles e h hu.2).2⟩, hu.2⟩⟩
      rw [he, show finiteRegionCharge P ((cell e.2).finsetCells ∩ U) = f e.1 e.2
        from (packet e h).targetCharge]
      simp [hv₁]
    · have he : ((cell v).finsetCells \ hole v) ∩ U = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨hv, hU⟩ := Finset.mem_inter.mp hu
        have hv' := ((cell v).mem_finsetCells_iff u).mp (Finset.mem_sdiff.mp hv).1
        rcases Finset.mem_union.mp ((packet e h).incident hU) with hs | hs
        · exact Set.disjoint_left.mp (hcell hv₁) hv' (((cell e.1).mem_finsetCells_iff u).mp hs)
        · exact Set.disjoint_left.mp (hcell hv₂) hv' (((cell e.2).mem_finsetCells_iff u).mp hs)
      simp [he, hv₁, hv₂, finiteRegionCharge]

/-- Place all nonzero canonical edge transfers. The input frames avoid
the previously reserved holes. The output includes every literal
carrier and its directed side charges in the punctured cells. -/
theorem TwoAxisCondition.exists_positive_fatComplexTransfers {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a)
    (haM : Nat.ModEq M a 1) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (Q : Finset (RectangleChargeRing P)) :
    ∃ K : ℕ, ∀ {V : Type} [LinearOrder V]
      (cell : V → HalfOpenLatticeBox 3) (hole : V → Finset (Site 3))
      (f : V → V → RectangleChargeRing P),
      (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) →
      (∀ v k, 2 * ((a * M : ℕ) : ℤ) ≤ (cell v).upper k - (cell v).lower k) →
      (∀ u v, f u v ≠ 0 → u < v) → (∀ u v, f u v ∈ Q) →
      ∀ (W : ∀ e : V × V, f e.1 e.2 ≠ 0 → OrientedFatFaceFrame cell (a * M) e.1 e.2)
        (gap : ℕ),
      (∀ e h k, k ≠ (W e h).frame.axis →
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
          (W e h).frame.box.upper k - (W e h).frame.box.lower k) →
      (∀ e h, Disjoint (W e h).frame.box.finsetCells (hole e.1 ∪ hole e.2)) →
      ∃ A : V × V → Finset (Site 3),
        (Pairwise fun e e' => Disjoint (A e) (A e')) ∧
        (∀ e, A e ⊆ ((cell e.1).finsetCells \ hole e.1) ∪
          ((cell e.2).finsetCells \ hole e.2)) ∧
        (∀ e, FiniteRegionTiling P (A e)) ∧
        (∀ e v, finiteRegionCharge P (((cell v).finsetCells \ hole v) ∩ A e) =
          (if v = e.2 then f e.1 e.2 else 0) - (if v = e.1 then f e.1 e.2 else 0)) ∧
        (∀ e h, ∃ T : DirectedFacePacket (K := K) P (W e h) (f e.1 e.2) gap, A e = T.region) ∧
        (∀ e, f e.1 e.2 = 0 → A e = ∅) := by
  classical
  obtain ⟨K, hK⟩ := hP.exists_uniform_directedFacePackets M a hMpos ha haM hM Q
  refine ⟨K, fun {V} _ cell hole f hcell hwidth hf hq W gap hframe hclear => ?_⟩
  let packet (e : V × V) (h : f e.1 e.2 ≠ 0) :
      DirectedFacePacket (K := K) P (W e h) (f e.1 e.2) gap :=
    Classical.choice (hK cell (W e h) _ (hq e.1 e.2) gap (hframe e h))
  exact positive_fatComplexTransfers_of_packets hMpos ha cell hole f hcell hwidth hf W gap (fun _ => K) packet hclear



/-- A uniformly thick connected cell chart requires only a bounded
number of original crossing carriers per shared interface. The local
filler is applied to the literal residual region of each cell. -/
theorem TwoAxisCondition.exists_routedFatComplex_fill {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a)
    (haM : Nat.ModEq M a 1) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (N : ℕ) (C : Finset (RectangleChargeRing P)) :
    ∃ K : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V],
      Fintype.card V ≤ N → ∀ (cell : V → HalfOpenLatticeBox 3) (hole : V → Finset (Site 3)),
      (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) →
      (∀ v k, 2 * ((a * M : ℕ) : ℤ) ≤ (cell v).upper k - (cell v).lower k) →
      ∀ (adj : V → V → Prop) (root : V), Symmetric adj →
      (∀ v, Relation.ReflTransGen adj root v) →
      (∀ v, finiteRegionCharge P ((cell v).finsetCells \ hole v) ∈ C) →
      finiteRegionCharge P (Finset.univ.biUnion (fun v => (cell v).finsetCells \ hole v)) = 0 →
      ∀ (frame : ∀ u v, u < v → adj u v → OrientedFatFaceFrame cell (a * M) u v)
        (gap : ℕ),
      (∀ u v huv hAdj k, k ≠ (frame u v huv hAdj).frame.axis →
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
          (frame u v huv hAdj).frame.box.upper k - (frame u v huv hAdj).frame.box.lower k) →
      (∀ u v huv hAdj, Disjoint (frame u v huv hAdj).frame.box.finsetCells (hole u ∪ hole v)) →
      (∀ (cross : V × V → Finset (Site 3)),
        (∀ u v, cross (u, v) = ∅ ∨ ∃ (huv : u < v) (hAdj : adj u v) (q : RectangleChargeRing P)
          (T : DirectedFacePacket (K := K) P (frame u v huv hAdj) q gap), cross (u, v) = T.region) →
        (Pairwise fun e e' => Disjoint (cross e) (cross e')) →
        ∀ v, finiteRegionCharge P (((cell v).finsetCells \ hole v) \ Finset.univ.biUnion cross) = 0 →
          FiniteRegionTiling P (((cell v).finsetCells \ hole v) \ Finset.univ.biUnion cross)) →
      FiniteRegionTiling P (Finset.univ.biUnion (fun v => (cell v).finsetCells \ hole v)) := by
  classical
  obtain ⟨Q, hQ⟩ := bounded_oriented_routing_finite_catalogue N C
  obtain ⟨K, hK⟩ := hP.exists_positive_fatComplexTransfers M a hMpos ha haM hM Q
  refine ⟨K, fun {V} _ _ hN cell hole hdis hwide adj root hsymm hconn hcharges hZero
    frame gap hSlot hClear hFill => ?_⟩
  let U (v : V) := (cell v).finsetCells \ hole v
  have hU : Pairwise fun v w => Disjoint (U v) (U w) := by
    intro v w hvw
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact Set.disjoint_left.mp (hdis hvw)
      (((cell v).mem_finsetCells_iff z).mp (Finset.mem_sdiff.mp hz).1)
      (((cell w).mem_finsetCells_iff z).mp (Finset.mem_sdiff.mp hz').1)
  have hsum : (∑ v, finiteRegionCharge P (U v)) = 0 := by
    have h := Finset.sum_biUnion (s := (Finset.univ : Finset V)) (t := U)
      (f := fun u => Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial u))
      (fun _ _ _ _ hvw => hU hvw)
    exact h.symm.trans hZero
  obtain ⟨f, hSupport, hBalance, hAlphabet⟩ :=
    hQ hN adj root hsymm hconn (fun v => finiteRegionCharge P (U v)) hcharges hsum
  let W (e : V × V) (he : f e.1 e.2 ≠ 0) : OrientedFatFaceFrame cell (a * M) e.1 e.2 :=
    frame _ _ (hSupport _ _ he).1 (hSupport _ _ he).2
  obtain ⟨cross, hPair, hSub, hTile, hRead, hFrom, hInactive⟩ := hK cell hole f hdis hwide
    (fun u v he => (hSupport u v he).1) hAlphabet W gap
    (fun e he => hSlot e.1 e.2 (hSupport _ _ he).1 (hSupport _ _ he).2)
    (fun e he => hClear e.1 e.2 (hSupport _ _ he).1 (hSupport _ _ he).2)
  apply fatComplex_assemble_of_literal_transfers U hU f hBalance cross hPair hSub hTile hRead
  apply hFill cross ?_ hPair
  intro u v
  rcases eq_or_ne (f u v) 0 with h | h
  · exact Or.inl (hInactive (u, v) h)
  · obtain ⟨T, hT⟩ := hFrom (u, v) h
    exact Or.inr ⟨(hSupport u v h).1, (hSupport u v h).2, f u v, T, hT⟩

end ContinuousRectangleTilings


