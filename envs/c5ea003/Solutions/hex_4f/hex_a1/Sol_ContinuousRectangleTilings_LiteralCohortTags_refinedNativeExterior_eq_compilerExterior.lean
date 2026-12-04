-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.refinedNativeExterior_eq_compilerExterior
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:17:24.751679+00:00
-- url     : https://prove2.me/submissions/d85e47c6-e74e-401e-9166-a685c4b1fd9b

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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling

/-! The literal cut inventory after splitting off each starting collar. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)









/-- Every literal physical prefix is covered exactly after separating the
ordinary cohort and all direct starting collars at its assigned height. -/
theorem refined_startingCut_prefix_eq
    (F carrier : ι → Finset (Site 3))
    (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
    (hRead : ∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val)
    (hY : ∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1)
    (hZ : ∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) :
    let K := Cut S level len start top
    let U := ↥(startingCollarSlots S level len start top)
    let owner : K ⊕ U → K := Sum.elim id (fun t => slotCut S level len start top t.val)
    let piece : K ⊕ U → Finset (Site 3) :=
      Sum.elim (fun z => (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)) (fun t => (C t).directInput)
    ∀ z, (Finset.univ.filter fun p => owner p = z).biUnion piece =
       cohortPrefixBase S level len start top F carrier z := by
  classical
  intro K U owner piece z
  have owner_iff (t : U) : owner (.inr t) = z ↔ t.val ∈ groups S level len start top z := by
    rw [mem_groups]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hSplit (t : U) : (C t).directInput ∪ (C t).remainingG =
      slotRawInput S level len start top F carrier t.val :=
    ((C t).directInput_union_remainingG (hY t) (hZ t)).trans (hRead t)
  ext x
  change (x ∈ (Finset.univ.filter fun p => owner p = z).biUnion piece) ↔
    x ∈ (groups S level len start top z).biUnion (slotRawInput S level len start top F carrier)
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p | t, hp, hx⟩
    · change p = z at hp
      subst p
      obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
      refine ⟨u, hu, ?_⟩
      by_cases h : u ∈ startingCollarSlots S level len start top
      · simp only [slotTrimmedInput, dif_pos h] at hxu
        rw [← hSplit ⟨u, h⟩]
        exact Finset.mem_union_right _ hxu
      · simpa only [slotTrimmedInput, dif_neg h] using hxu
    · exact ⟨t.val, (owner_iff t).mp hp, hSplit t ▸ Finset.mem_union_left _ hx⟩
  · rintro ⟨t, ht, hx⟩
    by_cases h : t ∈ startingCollarSlots S level len start top
    · let u : U := ⟨t, h⟩
      have hxu : x ∈ (C u).directInput ∪ (C u).remainingG := (hSplit u).symm ▸ hx
      rcases Finset.mem_union.mp hxu with hd | hr
      · exact ⟨.inr u, (owner_iff u).mpr ht, hd⟩
      · exact ⟨.inl z, rfl, Finset.mem_biUnion.mpr ⟨t, ht, by simpa only [slotTrimmedInput, dif_pos h] using hr⟩⟩
    · exact ⟨.inl z, rfl, Finset.mem_biUnion.mpr ⟨t, ht, by simpa only [slotTrimmedInput, dif_neg h] using hx⟩⟩

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! The finite native-node projection is precisely the literal event inventory. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

/-- Read all literal prefixes directly from the endpoint tags. -/
theorem mem_allCohortPrefixBases {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ)
    (start top : ℤ) (F carrier : ι → Finset (Site 3)) (x : Site 3) :
    x ∈ (Finset.univ : Finset (Cut S level len start top)).biUnion
      (cohortPrefixBase S level len start top F carrier) ↔
      ∃ t ∈ tags S level len start top, x ∈ if t.2 then F t.1 else carrier t.1 \ F t.1 := by
  classical
  constructor
  · intro h
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp h
    obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp hz
    exact ⟨t.val, t.property, hx⟩
  · rintro ⟨t, ht, hx⟩
    let z : Cut S level len start top := ⟨height level len t, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, (mem_groups S level len start top).mpr rfl, hx⟩⟩

/-- The stopped footprints included in native nodes and all literal F/G
prefix supports form the exact first-slice physical inventory. -/
theorem nativeTerminals_eq_parked_and_prefixes {ι : Type}
    (S : Finset ι) (start : ℤ) (H : ℕ) (level : ι → ℤ) (len : ι → ℕ)
    (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (hMeet : ∀ p ∈ S, 0 < len p ∧ level p < start + (H : ℤ) ∧ start < level p + (len p : ℤ))
    (hSize : ∀ p ∈ S, ∀ j, f p j ≤ L p j) :
    let top := start + (H : ℤ)
    let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (A p).footprint.finsetCells
    let carrier (p : ι) := (A p).carrier.finsetCells
    let terminal (p : ι) := (eventMode S level len start top p).nativeTerminals (anchor p) (side p) (f p) (L p)
    S.biUnion terminal = (parkedBandPorts S start H level len).biUnion F ∪
      (Finset.univ : Finset (Cut S level len start top)).biUnion (cohortPrefixBase S level len start top F carrier) := by
  classical
  intro top A F carrier terminal
  have piece (p : ι) (hp : p ∈ S) (x : Site 3) :
      x ∈ terminal p ↔ x ∈ F p ∨
        ((p, false) ∈ tags S level len start top ∧ x ∈ carrier p \ F p) := by
    have hG := (openCornerArenas_partitions (anchor p) (side p) (f p) (L p) (hSize p hp)).gTerminal_eq
    by_cases hr : (p, false) ∈ tags S level len start top <;>
      by_cases he : (p, true) ∈ tags S level len start top <;>
      simp [terminal, eventMode, hr, he, OpenCornerExteriorMode.nativeTerminals, F, A, carrier, hG] <;> tauto
  ext x
  simp only [Finset.mem_union, Finset.mem_biUnion (s := S), mem_allCohortPrefixBases]
  constructor
  · rintro ⟨p, hp, ht⟩
    rcases (piece p hp x).mp ht with hx | ⟨hs, hx⟩
    · by_cases he : (p, true) ∈ tags S level len start top
      · exact Or.inr ⟨(p, true), he, hx⟩
      · have hg := hMeet p hp
        have hTop : top ≤ level p + (len p : ℤ) := by
          by_contra hn
          exact he (mem_tags.mpr ⟨hp, hg.1, hg.2.2, lt_of_not_ge hn⟩)
        exact Or.inl (Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hg.1, hg.2.1, hTop⟩, hx⟩)
    · exact Or.inr ⟨(p, false), hs, hx⟩
  · rintro (hPark | ⟨⟨p, ending⟩, hTag, hx⟩)
    · obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hPark
      have hpS := (Finset.mem_filter.mp hp).1
      exact ⟨p, hpS, (piece p hpS x).mpr (Or.inl hx)⟩
    · have hpS := (mem_tags.mp hTag).1
      refine ⟨p, hpS, (piece p hpS x).mpr ?_⟩
      cases ending
      · exact Or.inr ⟨hTag, hx⟩
      · exact Or.inl hx

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! The solved native projected exterior is the exact exterior of the refined event compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

/-- Read back a common exterior after splitting off independently
positive starting collars. Their direct core belongs to the geometric
reserve ledger, including when it is absent from the ordinary comb. -/
theorem refinedNativeExterior_eq_compilerExterior_p2mProof_235a02aab656 {ι : Type}
    (S : Finset ι) (start : ℤ) (H : ℕ) (level : ι → ℤ) (len : ι → ℕ)
    (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (base stationary late : Finset (Site 3)) (path : ι → Finset (Site 3))
    (hMeet : ∀ p ∈ S, 0 < len p ∧ level p < start + (H : ℤ) ∧ start < level p + (len p : ℤ))
    (hSize : ∀ p ∈ S, ∀ j, f p j ≤ L p j) :
    let top := start + (H : ℤ)
    let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (A p).footprint.finsetCells
    let carrier (p : ι) := (A p).carrier.finsetCells
    let terminal (p : ι) := (eventMode S level len start top p).nativeTerminals (anchor p) (side p) (f p) (L p)
    let T := Cut S level len start top
    let D := ↥(startingCollarSlots S level len start top)
    let removed := S.biUnion fun p => terminal p ∪ path p
    let parked := (parkedBandPorts S start H level len).biUnion F ∪ stationary
    ∀ (C : D → StartingColumnCollar) (core : T → Finset (Site 3)),
      let input (z : T) := (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)
      let arena (z : T) := input z ∪ core z
      let direct (t : D) := (C t).directBase
      let directCore := Finset.univ.biUnion fun t => (C t).directCore
      (∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val) →
      (∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1) →
      (∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) →
      Finset.univ.biUnion core = (S.biUnion path) ∪ late →
      base \ (((stationary ∪ late) ∪ removed) ∪ directCore) =
        (base \ parked) \ Finset.univ.biUnion (Sum.elim arena direct) := by
  classical
  intro top A F carrier terminal T D removed parked C core input arena direct directCore hC hy hz hCore
  let owner : T ⊕ D → T := Sum.elim id (fun t => slotCut S level len start top t.val)
  let piece : T ⊕ D → Finset (Site 3) := Sum.elim input (fun t => (C t).directInput)
  have hPrefix (z : T) :
      (Finset.univ.filter fun p => owner p = z).biUnion piece = cohortPrefixBase S level len start top F carrier z :=
    refined_startingCut_prefix_eq S level len start top F carrier C hC hy hz z
  have hPiece : Finset.univ.biUnion piece =
      (Finset.univ : Finset T).biUnion (cohortPrefixBase S level len start top F carrier) := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
      refine Finset.mem_biUnion.mpr ⟨owner p, Finset.mem_univ _, ?_⟩
      rw [← hPrefix (owner p)]
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hp⟩
    · intro hx
      obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hx
      rw [← hPrefix z] at hz
      obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩
  have hDirect (t : D) : direct t = (C t).directInput ∪ (C t).directCore := by
    exact (Finset.sdiff_union_of_subset (C t).directCore_subset).symm
  have hArenas :
      Finset.univ.biUnion (Sum.elim arena direct) =
        (Finset.univ.biUnion piece ∪ Finset.univ.biUnion core) ∪ directCore := by
    ext x
    constructor
    · intro hx
      obtain ⟨z | t, _, hp⟩ := Finset.mem_biUnion.mp hx
      · change x ∈ input z ∪ core z at hp
        rcases Finset.mem_union.mp hp with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Sum.inl z, Finset.mem_univ _, h⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, h⟩))
      · change x ∈ direct t at hp
        rw [hDirect] at hp
        rcases Finset.mem_union.mp hp with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Sum.inr t, Finset.mem_univ _, h⟩))
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, h⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · rcases Finset.mem_union.mp h with hp | hc
        · obtain ⟨z | t, _, h⟩ := Finset.mem_biUnion.mp hp
          · exact Finset.mem_biUnion.mpr ⟨Sum.inl z, Finset.mem_univ _, Finset.mem_union_left _ h⟩
          · refine Finset.mem_biUnion.mpr ⟨Sum.inr t, Finset.mem_univ _, ?_⟩
            change x ∈ direct t
            rw [hDirect]
            exact Finset.mem_union_left _ h
        · obtain ⟨z, _, h⟩ := Finset.mem_biUnion.mp hc
          exact Finset.mem_biUnion.mpr ⟨Sum.inl z, Finset.mem_univ _, Finset.mem_union_right _ h⟩
      · obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp h
        refine Finset.mem_biUnion.mpr ⟨Sum.inr t, Finset.mem_univ _, ?_⟩
        change x ∈ direct t
        rw [hDirect]
        exact Finset.mem_union_right _ h
  have hRemoved : removed = S.biUnion terminal ∪ S.biUnion path := by
    ext x
    simp only [removed, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨p, hp, hx | hx⟩
      · exact Or.inl ⟨p, hp, hx⟩
      · exact Or.inr ⟨p, hp, hx⟩
    · rintro (⟨p, hp, hx⟩ | ⟨p, hp, hx⟩)
      · exact ⟨p, hp, Or.inl hx⟩
      · exact ⟨p, hp, Or.inr hx⟩
  rw [hArenas, hPiece, hCore, hRemoved]
  have hTerminal : S.biUnion terminal =
      (parkedBandPorts S start H level len).biUnion F ∪
        (Finset.univ : Finset T).biUnion (cohortPrefixBase S level len start top F carrier) :=
    nativeTerminals_eq_parked_and_prefixes S start H level len anchor side f L hMeet hSize
  rw [hTerminal]
  ext x
  simp only [parked, Finset.mem_sdiff, Finset.mem_union]
  tauto

end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.refinedNativeExterior_eq_compilerExterior_p2mProof_235a02aab656 := @ContinuousRectangleTilings.LiteralCohortTags.refinedNativeExterior_eq_compilerExterior_p2mProof_235a02aab656
