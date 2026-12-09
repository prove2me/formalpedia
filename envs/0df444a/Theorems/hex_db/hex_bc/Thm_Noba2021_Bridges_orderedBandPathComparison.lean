-- Prove2me | Theorems.hex_db.hex_bc.Thm_Noba2021_Bridges_orderedBandPathComparison
-- name    : Noba2021.Bridges.orderedBandPathComparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:45:45.533273+00:00
-- url     : https://prove2.me/theorems/dbbc04b3-44cd-5e91-beae-973170e07a46
-- title:
--   Ordered double-reflection bands preserve workload order
-- statement:
--   For an identical driving path up to a constant shift, reflected workloads with ordered lower and upper bands remain ordered after an ordered initial condition.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

private theorem monotonePostComparison (A B : ℝ → ℝ) (hA : Monotone A) (hB : Monotone B)
    (c : ℝ) (h0 : A c ≤ B c)
    (hinterval : ∀ s t : ℝ, c ≤ s → s ≤ t →
      (∀ u ∈ Ioc s t, B u < A u) → A t = A s)
    (hatom : ∀ t : ℝ, c ≤ t → B t < A t → leftLim A t = A t) :
    ∀ t : ℝ, c ≤ t → A t ≤ B t := by
  intro t ht
  by_contra! h
  let K : Set ℝ := {u | c ≤ u ∧ u ≤ t ∧ A u ≤ B u}
  have hmem : c ∈ K := ⟨le_rfl, ht, h0⟩
  have hne : K.Nonempty := ⟨c, hmem⟩
  have hb : BddAbove K := ⟨t, fun _ h => h.2.1⟩
  let p := sSup K
  have hp0 : c ≤ p := le_csSup hb hmem
  have hpt : p ≤ t := csSup_le hne fun _ h => h.2.1
  have hpos : ∀ u ∈ Ioc p t, B u < A u := by
    intro u hu
    by_contra! hAB
    have hmem' : u ∈ K := ⟨hp0.trans hu.1.le, hu.2, hAB⟩
    exact hu.1.not_ge (le_csSup hb hmem')
  have hAt : A t = A p := hinterval p t hp0 hpt hpos
  have hbad : B p < A p := (hB hpt).trans_lt (hAt ▸ h)
  have hpnot : p ∉ K := fun h => hbad.not_ge h.2.2
  have hlim : leftLim A p ≤ leftLim B p := by
    rw [hA.leftLim_eq_sSup]
    refine csSup_le ((nonempty_Iio (a := p)).image A) ?_
    rintro _ ⟨v, (hv : v < p), rfl⟩
    obtain ⟨r, hr, hvr⟩ := exists_lt_of_lt_csSup hne hv
    have hrp : r < p := (le_csSup hb hr).lt_of_ne fun e => hpnot (by change sSup K ∈ K; rw [← e]; exact hr)
    exact (hA hvr.le).trans (hr.2.2.trans (hB.le_leftLim hrp))
  exact hbad.not_ge ((hatom p hp0 hbad ▸ hlim).trans (hB.leftLim_le le_rfl))


private theorem noIncrease (A : StieltjesFunction ℝ) (E : Set ℝ)
    (hE : A.measure E = 0) :
    (∀ s t : ℝ, s ≤ t → Ioc s t ⊆ E → A t = A s) ∧
    (∀ t ∈ E, leftLim A t = A t) := by
  constructor
  · intro s t hst hsub
    have hh := measure_mono (μ := A.measure) hsub
    rw [hE, A.measure_Ioc] at hh
    exact le_antisymm (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hh)))
      (A.mono hst)
  · intro t ht
    have hh := measure_mono (μ := A.measure) (singleton_subset_iff.mpr ht)
    rw [hE,A.measure_singleton] at hh
    exact le_antisymm (A.mono.leftLim_le le_rfl)
      (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hh)))

theorem Noba2021.Bridges.orderedBandPathComparison (y : ℝ → ℝ) (k l₁ u₁ l₂ u₂ c : ℝ)
    (hl : l₁ ≤ l₂) (hu : u₁ ≤ u₂)
    (L₁ R₁ L₂ R₂ : StieltjesFunction ℝ)
    (h0 : R₁ c + L₂ c ≤ R₂ c + L₁ c + k)
    (h1 : ∀ t, y t - L₁ t + R₁ t ∈ Icc l₁ u₁)
    (h2 : ∀ t, y t + k - L₂ t + R₂ t ∈ Icc l₂ u₂)
    (hR₁ : R₁.measure {t | l₁ < y t - L₁ t + R₁ t} = 0)
    (hL₂ : L₂.measure {t | y t + k - L₂ t + R₂ t < u₂} = 0) :
    ∀ t ≥ c, y t - L₁ t + R₁ t ≤ y t + k - L₂ t + R₂ t := by sorry
