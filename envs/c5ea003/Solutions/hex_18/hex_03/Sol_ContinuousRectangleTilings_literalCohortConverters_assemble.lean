-- Prove2me | solution 1 for ContinuousRectangleTilings.literalCohortConverters_assemble
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T07:36:59.246121+00:00
-- url     : https://prove2.me/submissions/1deaa5bf-dc0c-4ace-bd05-4493ae8315a9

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
import Definitions.hex_57.hex_24.Def_RectangleTilingsCohortCapPattern
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_88.hex_2c.Def_RectangleTilingsLiteralCohortConverter
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Disjoint literal cohorts share one common transport interval. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

private theorem literalPrefix_subset_full (i : Fin 4) (start cut : ℤ) (height : ℕ)
    {A B : Finset (Site 3)} (hAB : A ⊆ B) (hstart : start ≤ cut) (hcut : cut ≤ start + (height : ℤ)) :
    literalPrefixRegion i start cut A ⊆ extrudedRegion i start height B := by
  have hfront : ((cut - start).toNat : ℤ) = cut - start := Int.toNat_of_nonneg (sub_nonneg.mpr hstart)
  intro u hu
  have h := (mem_extrudedRegion _ _ _ _ u).mp hu
  rw [hfront] at h
  exact (mem_extrudedRegion _ _ _ _ u).mpr ⟨h.1, by omega, hAB h.2.2⟩

private theorem literalTail_subset_full (i : Fin 4) (start cut : ℤ) (height : ℕ)
    {A B : Finset (Site 3)} (hAB : A ⊆ B) (hstart : start ≤ cut) (hcut : cut ≤ start + (height : ℤ)) :
    literalTailRegion i cut (start + (height : ℤ)) A ⊆ extrudedRegion i start height B := by
  have hrear : ((start + (height : ℤ) - cut).toNat : ℤ) = start + (height : ℤ) - cut :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hcut)
  intro u hu
  have h := (mem_extrudedRegion _ _ _ _ u).mp hu
  rw [hrear] at h
  exact (mem_extrudedRegion _ _ _ _ u).mpr ⟨hstart.trans h.1, by omega, hAB h.2.2⟩

/-- Different event cuts require no intervening height buffers here.
The whole-height projected background and each cohort converter use
the exact same transport interval and disjoint base projections. -/
theorem literalCohortConverters_assemble_p2mProof_db4e4a514796 {P : Finset (Box 4)} {ι : Type*}
    (i : Fin 4) (start : ℤ) (height : ℕ) (S : Finset ι) (base : Finset (Site 3))
    (arena input output : ι → Finset (Site 3)) (cut : ι → ℤ) (exports : ι → Finset (Site 4))
    (hArena : ∀ t ∈ S, arena t ⊆ base)
    (hApart : (S : Set ι).PairwiseDisjoint arena)
    (hInput : ∀ t ∈ S, input t ⊆ arena t) (hOutput : ∀ t ∈ S, output t ⊆ arena t)
    (hCut : ∀ t ∈ S, start ≤ cut t ∧ cut t ≤ start + (height : ℤ))
    (hExports : ∀ t ∈ S, exports t ⊆ extrudedRegion i start height (arena t))
    (hRepeat : ∀ R ∈ P, (R i : ℕ) ∣ height)
    (hExterior : FiniteRegionTiling (deleteAxisPalette P i) (base \ S.biUnion arena)) :
    let omitted (t : ι) := (literalPrefixRegion i start (cut t) (input t) ∪
        literalTailRegion i (cut t) (start + (height : ℤ)) (output t)) ∪ exports t
    (∀ t ∈ S, FiniteRegionTiling P (extrudedRegion i start height (arena t) \ omitted t)) →
      FiniteRegionTiling P (extrudedRegion i start height base \ S.biUnion omitted) := by
  intro omitted hFill
  let full (t : ι) := extrudedRegion i start height (arena t)
  let total := extrudedRegion i start height (S.biUnion arena)
  let outside := extrudedRegion i start height (base \ S.biUnion arena)
  let removed := S.biUnion omitted
  have hSub (t : ι) (ht : t ∈ S) : omitted t ⊆ full t :=
    Finset.union_subset (Finset.union_subset
      (literalPrefix_subset_full i start (cut t) height (hInput t ht) (hCut t ht).1 (hCut t ht).2)
      (literalTail_subset_full i start (cut t) height (hOutput t ht) (hCut t ht).1 (hCut t ht).2))
      (hExports t ht)
  have hDisj : (S : Set ι).PairwiseDisjoint full :=
    fun t ht s hs hts => extrudedRegion_disjoint i start height (hApart ht hs hts)
  have hTotal : S.biUnion full = total := (extrudedRegion_biUnion i start height S arena).symm
  have hRemoved : removed ⊆ total := by
    rw [← hTotal]
    intro u hu
    obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨t, ht, hSub t ht hu⟩
  have hUnion : S.biUnion (fun t => full t \ omitted t) = total \ removed := by
    rw [← hTotal]
    ext u
    simp only [removed, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨t, ht, hu, hNot⟩
      refine ⟨⟨t, ht, hu⟩, ?_⟩
      rintro ⟨s, hs, hr⟩
      by_cases he : t = s
      · subst s
        exact hNot hr
      · exact Finset.disjoint_left.mp (hDisj ht hs he) hu (hSub s hs hr)
    · rintro ⟨⟨t, ht, hu⟩, hn⟩
      exact ⟨t, ht, hu, fun ho => hn ⟨t, ht, ho⟩⟩
  have hTogether : FiniteRegionTiling P (total \ removed) := by
    rw [← hUnion]
    apply FiniteRegionTiling.biUnion
    · intro t ht s hs he
      exact (hDisj ht hs he).mono Finset.sdiff_subset Finset.sdiff_subset
    · exact hFill
  have hSep : Disjoint outside total := extrudedRegion_disjoint i start height Finset.sdiff_disjoint
  have hOuter : FiniteRegionTiling P outside := hExterior.extruded i start height hRepeat
  have hCover : outside ∪ total = extrudedRegion i start height base := by
    change extrudedRegion i start height (base \ S.biUnion arena) ∪
      extrudedRegion i start height (S.biUnion arena) = extrudedRegion i start height base
    have hA : S.biUnion arena ⊆ base := by
      intro u hu
      obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp hu
      exact hArena t ht hu
    ext u
    simp only [Finset.mem_union, mem_extrudedRegion, Finset.mem_sdiff]
    constructor
    · rintro (⟨hL, hR, hb, _⟩ | ⟨hL, hR, hU⟩)
      · exact ⟨hL, hR, hb⟩
      · exact ⟨hL, hR, hA hU⟩
    · rintro ⟨hL, hR, hb⟩
      by_cases hU : Fin.removeNth i u ∈ S.biUnion arena
      · exact Or.inr ⟨hL, hR, hU⟩
      · exact Or.inl ⟨hL, hR, hb, hU⟩
  have he : outside ∪ (total \ removed) = (outside ∪ total) \ removed := by
    ext u
    have hNot : u ∈ outside → u ∉ removed :=
      fun ho hr => Finset.disjoint_left.mp hSep ho (hRemoved hr)
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hJoin := hOuter.union hTogether (hSep.mono_right Finset.sdiff_subset)
  rw [he, hCover] at hJoin
  exact hJoin



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.literalCohortConverters_assemble_p2mProof_db4e4a514796 := @ContinuousRectangleTilings.literalCohortConverters_assemble_p2mProof_db4e4a514796
