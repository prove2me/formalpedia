-- Prove2me | solution 1 for ContinuousRectangleTilings.commonTransport_alignedStrip_positive
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T04:25:20.777482+00:00
-- url     : https://prove2.me/submissions/6d80981c-5b2f-4eb0-8022-7f96b6f0b8dc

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
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Exact projected charge and positive lifting on common-transport blocks. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators





/-- After obtaining the positive projected filler on each block, stack
it on its own literal normal support. Adjacent supports may have
different port inventories. -/
theorem commonTransportBlocks_positive {P : Finset (Box 4)} {ι : Type*}
    (I : Finset ι) (i : Fin 4) (M : ℕ) (hM : ∀ R ∈ P, (R i : ℕ) ∣ M)
    (start : ι → ℤ) (len : ι → ℕ) (projected : ι → Finset (Site 3))
    (hLen : ∀ k ∈ I, M ∣ len k)
    (hSupport : ∀ k ∈ I, ∀ l ∈ I, k ≠ l →
      start k + (len k : ℤ) ≤ start l ∨ start l + (len l : ℤ) ≤ start k)
    (hFill : ∀ k ∈ I, FiniteRegionTiling (deleteAxisPalette P i) (projected k)) :
    FiniteRegionTiling P (I.biUnion (fun k => extrudedRegion i (start k) (len k) (projected k))) := by
  apply FiniteRegionTiling.biUnion
  · intro k hk l hl hkl
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have h₁ := (mem_extrudedRegion _ _ _ _ _).mp hu
    have h₂ := (mem_extrudedRegion _ _ _ _ _).mp hv
    rcases hSupport k hk l hl hkl with h | h <;> omega
  · intro k hk
    exact (hFill k hk).extruded i (start k) (len k) (fun R hR => (hM R hR).trans (hLen k hk))

end ContinuousRectangleTilings

end

/-! Literal phase padding for the normal supports of processor blocks. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



private theorem phase_le_step_of_lt (M : ℕ) (hM : 0 < M) {a b : ℤ}
    (h : a ≡ b [ZMOD (M : ℤ)]) (hlt : a < b) : a + (M : ℤ) ≤ b := by
  have hd : (M : ℤ) ∣ b - a := Int.modEq_iff_dvd.mp h
  have hx : 0 < b - a := sub_pos.mpr hlt
  have hh := Int.le_of_dvd hx hd
  have hm : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  omega

/-- A one-period block either avoids a same-phase obstacle support,
or its whole normal interval lies in that literal support. -/
theorem phaseBlock_inside_or_disjoint (M : ℕ) (hM : 0 < M) (phase a b z : ℤ)
    (ha : a ≡ phase [ZMOD (M : ℤ)]) (hb : b ≡ phase [ZMOD (M : ℤ)])
    (hz : z ≡ phase [ZMOD (M : ℤ)]) :
    z + (M : ℤ) ≤ a ∨ b ≤ z ∨ (a ≤ z ∧ z + (M : ℤ) ≤ b) := by
  rcases le_or_gt b z with h | h
  · exact Or.inr (Or.inl h)
  rcases le_or_gt a z with hl | hl
  · exact Or.inr (Or.inr ⟨hl, phase_le_step_of_lt M hM (hz.trans hb.symm) h⟩)
  · exact Or.inl (phase_le_step_of_lt M hM (hz.trans ha.symm) hl)



theorem extrudedRegion_periodBlocks (i : Fin 4) (start : ℤ) (M n : ℕ) (F : Finset (Site 3)) :
    (Finset.range n).biUnion (fun k => extrudedRegion i (start + ((k * M : ℕ) : ℤ)) M F) =
      extrudedRegion i start (n * M) F := by
  induction n with
  | zero =>
    ext u
    simp [mem_extrudedRegion]
    omega
  | succ n ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih, Finset.union_comm]
    exact (extrudedRegion_append i F start (n * M) M).2.trans (by
      rw [Nat.succ_mul])

/-- Cutting out same-phase carriers on a target block removes whole
projected footprints. The proof uses their literal normal supports. -/
theorem phaseBlock_sdiff_alignedCarriers {ι : Type*} (i : Fin 4) (M : ℕ) (hM : 0 < M)
    (phase z : ℤ) (hz : z ≡ phase [ZMOD (M : ℤ)]) (F : Finset (Site 3))
    (I : Finset ι) (lower : ι → ℤ) (width : ι → ℕ) (base : ι → Finset (Site 3))
    (hL : ∀ t ∈ I, lower t ≡ phase [ZMOD (M : ℤ)])
    (hR : ∀ t ∈ I, lower t + (width t : ℤ) ≡ phase [ZMOD (M : ℤ)]) :
    let active := I.filter fun t => lower t ≤ z ∧ z + (M : ℤ) ≤ lower t + (width t : ℤ)
    extrudedRegion i z M F \ (I.biUnion fun t => extrudedRegion i (lower t) (width t) (base t)) =
      extrudedRegion i z M (F \ active.biUnion base) := by
  intro active
  ext u
  have hActive (t : ι) : t ∈ active ↔ t ∈ I ∧ lower t ≤ z ∧ z + (M : ℤ) ≤ lower t + (width t : ℤ) :=
    Finset.mem_filter
  simp only [Finset.mem_sdiff, Finset.mem_biUnion, mem_extrudedRegion]
  constructor
  · rintro ⟨⟨hl, hr, hF⟩, hAvoid⟩
    refine ⟨hl, hr, hF, ?_⟩
    rintro ⟨t, ht, hp⟩
    obtain ⟨ht', hLo, hHi⟩ := (hActive t).mp ht
    exact hAvoid ⟨t, ht', hLo.trans hl, hr.trans_le hHi, hp⟩
  · rintro ⟨hl, hr, hF, hAvoid⟩
    refine ⟨⟨hl, hr, hF⟩, ?_⟩
    rintro ⟨t, ht, htLo, htHi, hp⟩
    rcases phaseBlock_inside_or_disjoint M hM phase (lower t) (lower t + (width t : ℤ)) z
      (hL t ht) (hR t ht) hz with h | h | h
    · omega
    · omega
    · exact hAvoid ⟨t, (hActive t).mpr ⟨ht, h.1, h.2⟩, hp⟩

end ContinuousRectangleTilings

end

/-! A periodic target strip with literal aligned carriers and varying ports. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Positive projected fills produce the entire target strip with
straight carrier regions and target ports reserved on their exact
supports. The actual projected hole list is computed on each block. -/
theorem commonTransport_alignedStrip_positive_p2mProof_3af25e7d3f96 {P : Finset (Box 4)} {ι : Type*}
    (i : Fin 4) (M n : ℕ) (hMpos : 0 < M) (hM : ∀ R ∈ P, (R i : ℕ) ∣ M)
    (start : ℤ) (F : Finset (Site 3))
    (I : Finset ι) (lower : ι → ℤ) (width : ι → ℕ) (base : ι → Finset (Site 3))
    (hLo : ∀ t ∈ I, lower t ≡ start [ZMOD (M : ℤ)])
    (hHi : ∀ t ∈ I, lower t + (width t : ℤ) ≡ start [ZMOD (M : ℤ)])
    (ports : ℕ → Finset (Site 3)) :
    let z (k : ℕ) := start + ((k * M : ℕ) : ℤ)
    let active (k : ℕ) := I.filter fun t => lower t ≤ z k ∧ z k + (M : ℤ) ≤ lower t + (width t : ℤ)
    let carriers := I.biUnion fun t => extrudedRegion i (lower t) (width t) (base t)
    let target := (Finset.range n).biUnion fun k => extrudedRegion i (z k) M (ports k)
    (∀ k < n, FiniteRegionTiling (deleteAxisPalette P i) (F \ ((active k).biUnion base ∪ ports k))) →
    FiniteRegionTiling P (extrudedRegion i start (n * M) F \ (carriers ∪ target)) := by
  classical
  intro z active carriers target hFill
  have hz (k : ℕ) : z k ≡ start [ZMOD (M : ℤ)] := by
    have hd : (M : ℤ) ∣ ((k * M : ℕ) : ℤ) := by exact_mod_cast dvd_mul_left M k
    have he := (Int.ModEq.refl (n := (M : ℤ)) start).add (Int.modEq_zero_iff_dvd.mpr hd)
    simpa only [z, add_zero] using he
  have hStep {k l : ℕ} (h : k < l) : z k + (M : ℤ) ≤ z l := by
    have hs : (k + 1) * M ≤ l * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt h)
    have hs' : (((k + 1) * M : ℕ) : ℤ) ≤ ((l * M : ℕ) : ℤ) := by exact_mod_cast hs
    simp only [Nat.add_mul, Nat.one_mul, Nat.cast_add] at hs'
    change start + ((k * M : ℕ) : ℤ) + (M : ℤ) ≤ start + ((l * M : ℕ) : ℤ)
    omega
  have hLocal (k : ℕ) (hk : k < n) :
      extrudedRegion i (z k) M F \ (carriers ∪ target) =
        extrudedRegion i (z k) M (F \ ((active k).biUnion base ∪ ports k)) := by
    have hs : extrudedRegion i (z k) M F \ (carriers ∪ target) =
        (extrudedRegion i (z k) M F \ carriers) \ target := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    have hc : extrudedRegion i (z k) M F \ carriers =
        extrudedRegion i (z k) M (F \ (active k).biUnion base) :=
      phaseBlock_sdiff_alignedCarriers i M hMpos start (z k) (hz k) F I lower width base hLo hHi
    rw [hs, hc]
    ext u
    have htarget (hl : z k ≤ u i) (hr : u i < z k + (M : ℤ)) :
        u ∈ target ↔ i.removeNth u ∈ ports k := by
      constructor
      · intro hu
        obtain ⟨l, _, hu⟩ := Finset.mem_biUnion.mp hu
        obtain ⟨hl', hr', hb⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
        rcases lt_trichotomy k l with h | rfl | h
        · exact False.elim ((not_lt_of_ge ((hStep h).trans hl')) hr)
        · exact hb
        · exact False.elim ((not_lt_of_ge ((hStep h).trans hl)) hr')
      · intro hu
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk,
          (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hr, hu⟩⟩
    simp only [Finset.mem_sdiff, mem_extrudedRegion, Finset.mem_union, not_or]
    constructor
    · rintro ⟨⟨hl, hr, hF, hA⟩, hT⟩
      exact ⟨hl, hr, hF, hA, fun hp => hT ((htarget hl hr).mpr hp)⟩
    · rintro ⟨hl, hr, hF, hA, hP⟩
      exact ⟨⟨hl, hr, hF, hA⟩, fun ht => hP ((htarget hl hr).mp ht)⟩
  have hcover : (Finset.range n).biUnion
      (fun k => extrudedRegion i (z k) M (F \ ((active k).biUnion base ∪ ports k))) =
        extrudedRegion i start (n * M) F \ (carriers ∪ target) := by
    rw [← extrudedRegion_periodBlocks i start M n F]
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, h⟩
      have h' := Finset.mem_sdiff.mp ((hLocal k hk).symm ▸ h)
      exact ⟨⟨k, hk, h'.1⟩, h'.2⟩
    · rintro ⟨⟨k, hk, h⟩, hNot⟩
      exact ⟨k, hk, (hLocal k hk) ▸ (Finset.mem_sdiff.mpr ⟨h, hNot⟩)⟩
  rw [← hcover]
  apply commonTransportBlocks_positive (M := M) (hM := hM)
  · exact fun _ _ => dvd_refl _
  · intro k _ l _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (hStep h)
    · exact Or.inr (hStep h)
  · intro k hk
    exact hFill k (Finset.mem_range.mp hk)

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.commonTransport_alignedStrip_positive_p2mProof_3af25e7d3f96 := @ContinuousRectangleTilings.commonTransport_alignedStrip_positive_p2mProof_3af25e7d3f96
