-- Prove2me | solution 1 for ContinuousRectangleTilings.LongRunExportAt.join_splitExports
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:15:36.215272+00:00
-- url     : https://prove2.me/submissions/74d51904-d284-4ceb-9ac7-bab057be402c

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_03.hex_06.Def_RectangleTilingsSplitLongRunExport
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Assemble both positive halves while preserving the single original
physical region and the actual transverse separation of their exports. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings.LongRunExportAt

theorem join_splitExports_p2mProof_0706fba82833 {P : Finset (Box 4)} {normal : Fin 4} {B physical : HalfOpenLatticeBox 3}
    {exit : Fin 3} {start : ℤ} {left right a K : ℕ}
    (L : LongRunExportAt P normal B physical exit start left a K)
    (R : LongRunExportAt P normal B physical exit (start + (left : ℤ)) right a K)
    (M : ℕ) (hLP : M ∣ left) (hRP : M ∣ right) (hLeft : 0 < left) (hRight : 0 < right) :
    let idx := Fin L.count ⊕ Fin R.count
    let ports := Sum.elim L.port R.port
    let old := extrudedRegion normal start (left + right) physical.finsetCells
    let full := extrudedRegion normal start (left + right) B.finsetCells
    let reserved := (Finset.univ : Finset idx).biUnion fun p => (ports p).finsetCells
    (Fintype.card idx ≤ 2 * K) ∧
    (∀ p : idx, start ≤ (ports p).lower normal ∧ (ports p).lower normal < (ports p).upper normal ∧
      (ports p).upper normal ≤ start + ((left + right : ℕ) : ℤ) ∧
      (M : ℤ) ∣ (ports p).upper normal - (ports p).lower normal) ∧
    (∀ p : idx, (ports p).upper (normal.succAbove exit) = B.upper exit ∧
      ∀ j ≠ normal, (a : ℤ) ≤ (ports p).upper j - (ports p).lower j) ∧
    Pairwise (fun p q : idx => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
    Disjoint old reserved ∧ old ∪ reserved ⊆ full ∧
    FiniteRegionTiling P (full \ (old ∪ reserved)) := by
  classical
  intro idx ports old full reserved
  let lo := extrudedRegion normal start left physical.finsetCells
  let ro := extrudedRegion normal (start + (left : ℤ)) right physical.finsetCells
  let lf := extrudedRegion normal start left B.finsetCells
  let rf := extrudedRegion normal (start + (left : ℤ)) right B.finsetCells
  let lp := (Finset.univ : Finset (Fin L.count)).biUnion fun p => (L.port p).finsetCells
  let rp := (Finset.univ : Finset (Fin R.count)).biUnion fun p => (R.port p).finsetCells
  have hOld : lo ∪ ro = old := (extrudedRegion_append normal physical.finsetCells start left right).2
  obtain ⟨hApart, hFull⟩ := extrudedRegion_append normal B.finsetCells start left right
  change Disjoint lf rf at hApart
  change lf ∪ rf = full at hFull
  have hPorts : lp ∪ rp = reserved := by
    ext u
    change (u ∈ lp ∪ rp) ↔ u ∈ (Finset.univ : Finset idx).biUnion (fun p => (ports p).finsetCells)
    simp only [lp, rp, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
      · exact ⟨Sum.inl p, hp⟩
      · exact ⟨Sum.inr p, hp⟩
    · rintro ⟨p, hp⟩
      cases p with
      | inl p => exact Or.inl ⟨p, hp⟩
      | inr p => exact Or.inr ⟨p, hp⟩
  have hL : lo ∪ lp ⊆ lf := L.contained
  have hR : ro ∪ rp ⊆ rf := R.contained
  have hLO : lo ⊆ lf := Finset.subset_union_left.trans hL
  have hLP' : lp ⊆ lf := Finset.subset_union_right.trans hL
  have hRO : ro ⊆ rf := Finset.subset_union_left.trans hR
  have hRP' : rp ⊆ rf := Finset.subset_union_right.trans hR
  have hPortL (p : Fin L.count) : (L.port p).finsetCells ⊆ lf := fun _ hu =>
    hLP' (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩)
  have hPortR (p : Fin R.count) : (R.port p).finsetCells ⊆ rf := fun _ hu =>
    hRP' (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hl := L.count_le
    have hr := R.count_le
    simp only [idx, Fintype.card_sum, Fintype.card_fin]
    omega
  · intro p
    cases p with
    | inl p =>
        change start ≤ (L.port p).lower normal ∧ (L.port p).lower normal < (L.port p).upper normal ∧
          (L.port p).upper normal ≤ start + ((left + right : ℕ) : ℤ) ∧
          (M : ℤ) ∣ (L.port p).upper normal - (L.port p).lower normal
        rw [(L.geometry p).1, (L.geometry p).2.1, add_sub_cancel_left]
        exact ⟨le_rfl, by omega, by push_cast; omega,
          Int.natCast_dvd_natCast.mpr hLP⟩
    | inr p =>
        change start ≤ (R.port p).lower normal ∧ (R.port p).lower normal < (R.port p).upper normal ∧
          (R.port p).upper normal ≤ start + ((left + right : ℕ) : ℤ) ∧
          (M : ℤ) ∣ (R.port p).upper normal - (R.port p).lower normal
        rw [(R.geometry p).1, (R.geometry p).2.1, add_sub_cancel_left]
        exact ⟨by omega, by omega, by push_cast; omega,
          Int.natCast_dvd_natCast.mpr hRP⟩
  · intro p
    cases p with
    | inl p => exact (L.geometry p).2.2
    | inr p => exact (R.geometry p).2.2
  · intro p q hne
    cases p with
    | inl p =>
        cases q with
        | inl q => exact L.apart (fun h => hne (congrArg Sum.inl h))
        | inr q => exact hApart.mono (hPortL p) (hPortR q)
    | inr p =>
        cases q with
        | inl q => exact hApart.symm.mono (hPortR p) (hPortL q)
        | inr q => exact R.apart (fun h => hne (congrArg Sum.inr h))
  · rw [← hOld, ← hPorts, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨L.disjoint, hApart.mono hLO hRP'⟩, ⟨hApart.symm.mono hRO hLP', R.disjoint⟩⟩
  · rw [← hOld, ← hPorts, ← hFull, show (lo ∪ ro) ∪ (lp ∪ rp) = (lo ∪ lp) ∪ (ro ∪ rp) by ac_rfl]
    exact Finset.union_subset_union hL hR
  · rw [← hOld, ← hPorts, ← hFull]
    have hLit : (lf ∪ rf) \ ((lo ∪ ro) ∪ (lp ∪ rp)) = (lf \ (lo ∪ lp)) ∪ (rf \ (ro ∪ rp)) := by
      ext u
      have ha : ¬(u ∈ lf ∧ u ∈ rf) := fun h => Finset.disjoint_left.mp hApart h.1 h.2
      have hb : u ∈ lo → u ∈ lf := fun hu => hLO hu
      have hc : u ∈ ro → u ∈ rf := fun hu => hRO hu
      have hd : u ∈ lp → u ∈ lf := fun hu => hLP' hu
      have he : u ∈ rp → u ∈ rf := fun hu => hRP' hu
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨h | h, hfree⟩
        · exact Or.inl ⟨h, fun h' => hfree (by
            rcases h' with h' | h'
            · exact Or.inl (Or.inl h')
            · exact Or.inr (Or.inl h'))⟩
        · exact Or.inr ⟨h, fun h' => hfree (by
            rcases h' with h' | h'
            · exact Or.inl (Or.inr h')
            · exact Or.inr (Or.inr h'))⟩
      · rintro (⟨h, hfree⟩ | ⟨h, hfree⟩)
        · refine ⟨Or.inl h, ?_⟩
          rintro ((h' | h') | (h' | h'))
          · exact hfree (Or.inl h')
          · exact ha ⟨h, hc h'⟩
          · exact hfree (Or.inr h')
          · exact ha ⟨h, he h'⟩
        · refine ⟨Or.inr h, ?_⟩
          rintro ((h' | h') | (h' | h'))
          · exact ha ⟨hb h', h⟩
          · exact hfree (Or.inl h')
          · exact ha ⟨hd h', h⟩
          · exact hfree (Or.inr h')
    rw [hLit]
    exact (FiniteRegionTiling.union L.positive R.positive
      (hApart.mono Finset.sdiff_subset Finset.sdiff_subset))

end ContinuousRectangleTilings.LongRunExportAt

end

theorem solution : type_of% @ContinuousRectangleTilings.LongRunExportAt.join_splitExports_p2mProof_0706fba82833 := @ContinuousRectangleTilings.LongRunExportAt.join_splitExports_p2mProof_0706fba82833
