-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.physicalBand_punctures_prefill_eq_cohortPrefixes_parked
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:15:23.667626+00:00
-- url     : https://prove2.me/submissions/94a6a020-aa17-4aba-ba05-8fbae0b14f2f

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
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_88.hex_2c.Def_RectangleTilingsLiteralCohortConverter
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Reconstruct the original punctures from the literal F/G event cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings

/-- A single physical footprint contributes either an ending prefix or a
stationary column, and also a starting complement when it starts inside
the band. The carrier below that starting cut is the exact added prefill. -/
theorem literalPhysicalBand_port_overlay (i : Fin 4) (start : ℤ) (H : ℕ)
    (level : ℤ) (len : ℕ) (F C : Finset (Site 3)) (hF : F ⊆ C) :
    let top := start + (H : ℤ)
    let last := level + (len : ℤ)
    let starting := 0 < len ∧ start < level ∧ level < top
    let ending := 0 < len ∧ start < last ∧ last < top
    let parked := 0 < len ∧ level < top ∧ top ≤ last
    let physical := extrudedRegion i level len F ∩ extrudedRegion i start H F
    let prefill := if starting then literalPrefixRegion i start level C else ∅
    let G := if starting then literalPrefixRegion i start level (C \ F) else ∅
    let E := if ending then literalPrefixRegion i start last F else ∅
    let S := if parked then extrudedRegion i start H F else ∅
    Disjoint physical prefill ∧ physical ∪ prefill = (G ∪ E) ∪ S := by
  intro top last starting ending parked physical prefill G E S
  have hPrefix (t : ℤ) (u : Site 4) (h : start ≤ t) (B : Finset (Site 3)) :
      u ∈ literalPrefixRegion i start t B ↔ start ≤ u i ∧ u i < t ∧ i.removeNth u ∈ B := by
    unfold literalPrefixRegion
    rw [mem_extrudedRegion, Int.toNat_of_nonneg (sub_nonneg.mpr h)]
    have he : start + (t - start) = t := by omega
    rw [he]
  constructor
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    by_cases h : starting
    · have hStart : start ≤ level := h.2.1.le
      rw [show prefill = literalPrefixRegion i start level C by simp [prefill, h],
        hPrefix level u hStart C] at hv
      have he := (mem_extrudedRegion _ _ _ _ u).mp (Finset.mem_inter.mp hu).1
      omega
    · simp [prefill, h] at hv
  · ext u
    let p := i.removeNth u
    have hP : u ∈ physical ↔
        (level ≤ u i ∧ u i < last) ∧ (start ≤ u i ∧ u i < top) ∧ p ∈ F := by
      simp only [physical, Finset.mem_inter, mem_extrudedRegion, p, top, last]
      tauto
    have hPre : u ∈ prefill ↔ starting ∧ start ≤ u i ∧ u i < level ∧ p ∈ C := by
      by_cases h : starting
      · simp [prefill, h, hPrefix level u h.2.1.le, p]
      · simp [prefill, h]
    have hG : u ∈ G ↔ starting ∧ start ≤ u i ∧ u i < level ∧ p ∈ C ∧ p ∉ F := by
      by_cases h : starting
      · simp [G, h, hPrefix level u h.2.1.le, p, Finset.mem_sdiff]
      · simp [G, h]
    have hE : u ∈ E ↔ ending ∧ start ≤ u i ∧ u i < last ∧ p ∈ F := by
      by_cases h : ending
      · simp [E, h, hPrefix last u h.2.1.le, p]
      · simp [E, h]
    have hS : u ∈ S ↔ parked ∧ start ≤ u i ∧ u i < top ∧ p ∈ F := by
      by_cases h : parked
      · simp [S, h, mem_extrudedRegion, top, p]
      · simp [S, h]
    simp only [Finset.mem_union, hP, hPre, hG, hE, hS]
    by_cases hMem : p ∈ F
    · have hC : p ∈ C := hF hMem
      simp only [hMem, hC, and_true, not_true_eq_false, and_false, false_or]
      unfold starting ending parked top last
      omega
    · simp [hMem]

namespace LiteralCohortTags

variable {ι : Type}















/-- The exact aggregate physical ledger. All physical punctures are
clipped to the band first, including the ports crossing either boundary. -/
theorem physicalBand_punctures_prefill_eq_cohortPrefixes_parked_p2mProof_05110e49af1f
    (S : Finset ι) (i : Fin 4) (start : ℤ) (H : ℕ)
    (level : ι → ℤ) (len : ι → ℕ) (F C : ι → Finset (Site 3)) (hF : ∀ t ∈ S, F t ⊆ C t) :
    let top := start + (H : ℤ)
    let prefixes := (Finset.univ : Finset (Cut S level len start top)).biUnion fun z =>
      literalPrefixRegion i start z.val (cohortPrefixBase S level len start top F C z)
    physicalBandPunctures S i start H level len F ∪ physicalBandPrefill S i start H level len C =
      prefixes ∪ extrudedRegion i start H ((parkedBandPorts S start H level len).biUnion F) := by
  classical
  intro top prefixes
  let G (t : ι) := if 0 < len t ∧ start < level t ∧ level t < top then
    literalPrefixRegion i start (level t) (C t \ F t) else ∅
  let E (t : ι) := if 0 < len t ∧ start < level t + (len t : ℤ) ∧ level t + (len t : ℤ) < top then
    literalPrefixRegion i start (level t + (len t : ℤ)) (F t) else ∅
  let P (t : ι) := if 0 < len t ∧ level t < top ∧ top ≤ level t + (len t : ℤ) then
    extrudedRegion i start H (F t) else ∅
  let before (t : ι) := if 0 < len t ∧ start < level t ∧ level t < top then
    literalPrefixRegion i start (level t) (C t) else ∅
  let physical (t : ι) := extrudedRegion i (level t) (len t) (F t) ∩ extrudedRegion i start H (F t)
  have split_before : physicalBandPrefill S i start H level len C = S.biUnion before := by
    ext u
    simp only [physicalBandPrefill, before, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨t, ⟨ht, h⟩, hu⟩
      change 0 < len t ∧ start < level t ∧ level t < top at h
      exact ⟨t, ht, by simpa only [if_pos h] using hu⟩
    · rintro ⟨t, ht, hu⟩
      by_cases h : 0 < len t ∧ start < level t ∧ level t < top
      · exact ⟨t, ⟨ht, h⟩, by simpa only [if_pos h] using hu⟩
      · simp only [if_neg h, Finset.notMem_empty] at hu
  have split_park : extrudedRegion i start H ((parkedBandPorts S start H level len).biUnion F) = S.biUnion P := by
    rw [extrudedRegion_biUnion]
    ext u
    simp only [parkedBandPorts, P, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨t, ⟨ht, h⟩, hu⟩
      change 0 < len t ∧ level t < top ∧ top ≤ level t + (len t : ℤ) at h
      exact ⟨t, ht, by simpa only [if_pos h] using hu⟩
    · rintro ⟨t, ht, hu⟩
      by_cases h : 0 < len t ∧ level t < top ∧ top ≤ level t + (len t : ℤ)
      · exact ⟨t, ⟨ht, h⟩, by simpa only [if_pos h] using hu⟩
      · simp only [if_neg h, Finset.notMem_empty] at hu
  have split_prefix : prefixes = S.biUnion (fun t => G t ∪ E t) := by
    ext u
    simp only [prefixes, literalPrefixRegion, cohortPrefixBase, extrudedRegion_biUnion,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨z, t, ht, hu⟩
      have h := mem_tags.mp t.property
      have hz := (mem_groups S level len start top).mp ht
      rw [← hz] at hu
      rcases t with ⟨⟨v, kind⟩, hkind⟩
      refine ⟨v, h.1, ?_⟩
      cases he : kind with
      | false =>
        left
        have hs : 0 < len v ∧ start < level v ∧ level v < top := by simpa [height, he] using h.2
        simpa [G, hs, height, he] using hu
      | true =>
        right
        have hs : 0 < len v ∧ start < level v + (len v : ℤ) ∧ level v + (len v : ℤ) < top := by
          simpa [height, he] using h.2
        simpa [E, hs, height, he] using hu
    · rintro ⟨v, hv, hu⟩
      rcases hu with hG | hE
      · by_cases he : 0 < len v ∧ start < level v ∧ level v < top
        · let t : Slot S level len start top := ⟨(v, false), mem_tags.mpr ⟨hv, by simpa [height] using he⟩⟩
          let z : Cut S level len start top := ⟨level v, Finset.mem_image.mpr ⟨t.val, t.property, rfl⟩⟩
          exact ⟨z, t, (mem_groups S level len start top).mpr rfl, by simpa [G, he, z, t] using hG⟩
        · simp [G, he] at hG
      · by_cases he : 0 < len v ∧ start < level v + (len v : ℤ) ∧ level v + (len v : ℤ) < top
        · let t : Slot S level len start top := ⟨(v, true), mem_tags.mpr ⟨hv, by simpa [height] using he⟩⟩
          let z : Cut S level len start top := ⟨level v + (len v : ℤ),
            Finset.mem_image.mpr ⟨t.val, t.property, rfl⟩⟩
          exact ⟨z, t, (mem_groups S level len start top).mpr rfl, by simpa [E, he, z, t] using hE⟩
        · simp [E, he] at hE
  have hPort (t : ι) (ht : t ∈ S) : physical t ∪ before t = (G t ∪ E t) ∪ P t :=
    (literalPhysicalBand_port_overlay i start H (level t) (len t) (F t) (C t) (hF t ht)).2
  rw [split_before, split_prefix, split_park]
  change S.biUnion physical ∪ S.biUnion before = _
  rw [← Finset.biUnion_union, ← Finset.biUnion_union]
  exact Finset.biUnion_congr rfl hPort







end LiteralCohortTags

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.physicalBand_punctures_prefill_eq_cohortPrefixes_parked_p2mProof_05110e49af1f := @ContinuousRectangleTilings.LiteralCohortTags.physicalBand_punctures_prefill_eq_cohortPrefixes_parked_p2mProof_05110e49af1f
