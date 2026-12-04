-- Prove2me | Definitions.hex_47.hex_33.Def_MetricVoting_Gibbs_WeightedStability
-- name    : MetricVoting_Gibbs_WeightedStability
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:06:31.818545+00:00
-- url     : https://prove2.me/theorems/473353c5-74fd-53b2-81fb-c1fbd36651f1
-- title:
--   Weighted Gibbs stability under a local energy change
-- statement:
--   This file formalizes the display-by-display proof of
--   `lem:energy-dependent-gibbs`.  The finite-energy restrictions from the paper
--   are represented explicitly; infinite-energy states have Gibbs probability
--   zero by `probability_apply_of_infinite`.

import Definitions.hex_d1.hex_4d.Def_MetricVoting_Gibbs_Stability
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Weighted Gibbs stability under a local energy change

This file formalizes the display-by-display proof of
`lem:energy-dependent-gibbs`.  The finite-energy restrictions from the paper
are represented explicitly; infinite-energy states have Gibbs probability
zero by `probability_apply_of_infinite`.
-/

set_option autoImplicit false

namespace MetricVoting.Gibbs

open scoped BigOperators ENNReal
open Set

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- Finite-energy states at or below the cutoff used in the stability proof. -/
def sublevelStates (E : Ω → ENNReal) (M : ℝ) : Finset Ω :=
  Finset.univ.filter fun ω ↦ E ω ≠ ⊤ ∧ (E ω).toReal ≤ M

/-- The one-sided local energy change assumed in
`lem:energy-dependent-gibbs`. -/
def LocalEnergyDrift (K : ℕ) (Δ : ℝ)
    (E E' : Ω → ENNReal) : Prop :=
  ∀ ω, E ω ≠ ⊤ →
    Δ ≤ 1 / (4 * ((K : ℝ) * (E ω).toReal + 1)) →
      E' ω ≠ ⊤ ∧
        |(E' ω).toReal - (E ω).toReal| ≤
          driftPolynomial K (E ω).toReal * Δ

/-- The four conditions grouped in `eq:smallness-conditions`, together with
the defining relation for the manuscript cutoff
`M = (64 K s)^{-1/2}`. -/
structure StabilitySmallness (K : ℕ) (B D s M : ℝ) : Prop where
  cutoff_sq : 64 * K * s * M ^ 2 = 1
  cutoff_pos : 0 < M
  energy_cutoff : B + 3 ≤ M
  drift_cutoff : s ≤ 1 / (4 * (K * M + 1))
  exponential_tail : (1 + M) * Real.exp (-(M - B - 1)) ≤ s
  moment_scale : D * s ≤ 1 / 12

/-- The positive part used in the paper's weighted discrepancy. -/
def positivePart (x : ℝ) : ℝ := max x 0

/-- One directional half of the left-hand side of
`eq:energy-weighted-positive-part-bound`. -/
def weightedPositiveDiscrepancy (η : ℝ) (E E' : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (hfinite' : ∃ ω, E' ω ≠ ⊤) : ℝ :=
  ∑ ω : Ω, positivePart
      (probability η E hfinite ω - probability η E' hfinite' ω) *
        (1 + finiteEnergy E ω)

theorem driftPolynomial_nonneg (K : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ driftPolynomial K t := by
  unfold driftPolynomial
  positivity

theorem realPartition_eq_sum_rawWeight (η : ℝ) (E : Ω → ENNReal) :
    realPartition η E = ∑ ω : Ω, (rawWeight η E ω).toReal := by
  rw [realPartition, partition]
  exact ENNReal.toReal_sum (fun ω _ ↦ rawWeight_ne_top η E ω)

/-- `eq:sublevel-weight-control`. -/
theorem sublevel_weight_control (K : ℕ) (s M t : ℝ)
    (hK : 1 ≤ K) (hs : 0 < s) (hM : 1 ≤ M)
    (hcutoff : 64 * K * s * M ^ 2 = 1)
    (ht0 : 0 ≤ t) (htM : t ≤ M) :
    s * driftPolynomial K t ≤ 1 / 4 := by
  have hKM : (0 : ℝ) ≤ K := by positivity
  have h1tM : 1 + t ≤ 1 + M := by linarith
  have hpoly : driftPolynomial K t ≤ 4 * K * (1 + t) ^ 2 :=
    driftPolynomial_le K t hK ht0
  have hs0 : 0 ≤ s := hs.le
  calc
    s * driftPolynomial K t ≤ s * (4 * K * (1 + t) ^ 2) :=
      mul_le_mul_of_nonneg_left hpoly hs0
    _ ≤ s * (4 * K * (1 + M) ^ 2) := by
      gcongr
    _ ≤ s * (4 * K * (2 * M) ^ 2) := by
      have hbase : 0 ≤ 1 + M := by linarith
      have htwo : 1 + M ≤ 2 * M := by linarith
      gcongr
    _ = 1 / 4 := by
      nlinarith

/-- `eq:sublevel-drift-condition`. -/
theorem sublevel_drift_condition (K : ℕ) (η Δ s M t : ℝ)
    (hη : 1 ≤ η) (hs : s = η * Δ) (hΔ0 : 0 ≤ Δ)
    (hsmall : s ≤ 1 / (4 * (K * M + 1)))
    (ht0 : 0 ≤ t) (htM : t ≤ M) :
    Δ ≤ 1 / (4 * (K * t + 1)) := by
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hden_t : 0 < 4 * (K * t + 1) := by positivity
  have hden_M : 0 < 4 * (K * M + 1) := by
    have hM0 : 0 ≤ M := ht0.trans htM
    positivity
  have hΔs : Δ ≤ s := by
    rw [hs]
    nlinarith
  have hinv : 1 / (4 * (K * M + 1)) ≤ 1 / (4 * (K * t + 1)) := by
    apply one_div_le_one_div_of_le hden_t
    nlinarith
  exact hΔs.trans (hsmall.trans hinv)

/-- A finite Gibbs law assigns total mass one to the disjoint union of its
finite sublevel and finite tail. -/
theorem sum_sublevel_add_tail_probability (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (M : ℝ) :
    (∑ ω ∈ sublevelStates E M, probability η E hfinite ω) +
        weightedTail η E hfinite 0 M = 1 := by
  classical
  have hdisjoint : Disjoint (sublevelStates E M) (tailStates E M) := by
    refine Finset.disjoint_left.mpr ?_
    intro ω hlow htail
    have hlow' : E ω ≠ ⊤ ∧ (E ω).toReal ≤ M := by
      simpa only [sublevelStates, Finset.mem_filter, Finset.mem_univ, true_and] using hlow
    have htail' : E ω ≠ ⊤ ∧ M < (E ω).toReal := by
      simpa only [tailStates, Finset.mem_filter, Finset.mem_univ, true_and] using htail
    exact (not_lt_of_ge hlow'.2) htail'.2
  have hfinite_union :
      sublevelStates E M ∪ tailStates E M =
        Finset.univ.filter fun ω ↦ E ω ≠ ⊤ := by
    ext ω
    simp only [sublevelStates, tailStates, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hfin, _⟩ | ⟨hfin, _⟩)
      · exact hfin
      · exact hfin
    · intro hfin
      by_cases hle : (E ω).toReal ≤ M
      · exact Or.inl ⟨hfin, hle⟩
      · exact Or.inr ⟨hfin, lt_of_not_ge hle⟩
  have hfinite_mass :
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ E ω ≠ ⊤),
          probability η E hfinite ω = 1 := by
    calc
      (∑ ω ∈ Finset.univ.filter (fun ω ↦ E ω ≠ ⊤),
          probability η E hfinite ω) =
          ∑ ω : Ω, probability η E hfinite ω := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro ω _ hnot
        have htop : E ω = ⊤ := by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] using hnot
        exact probability_apply_of_infinite η E hfinite ω htop
      _ = 1 := sum_probability_eq_one η E hfinite
  rw [weightedTail]
  simp only [pow_zero, mul_one]
  rw [← Finset.sum_union hdisjoint, hfinite_union]
  exact hfinite_mass

/-- `eq:tail-control`, including all three inequalities in the display. -/
theorem tail_control (η B s M : ℝ) (r : ℕ) (E : Ω → ENNReal)
    (hη : 1 ≤ η) (hB0 : 0 ≤ B)
    (hfinite : ∃ ω, E ω ≠ ⊤)
    (hB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B)
    (hcard : Real.log (Fintype.card Ω) ≤ η)
    (hr : r ≤ 1) (hM : B + 3 ≤ M)
    (hexponential : (1 + M) * Real.exp (-(M - B - 1)) ≤ s) :
    weightedTail η E hfinite r M ≤ s := by
  have hM0 : 0 ≤ M := by linarith
  have hrM : (r : ℝ) ≤ 1 + M := by
    have hrR : (r : ℝ) ≤ 1 := by exact_mod_cast hr
    linarith
  have hanti : AntitoneOn (weightedKernel η r) (Ici M) :=
    weightedKernel_antitoneOn η r M hη hM0 hrM
  have htail := gibbs_weighted_tail_bound η B M r E hη hM0 hfinite hB hanti
  have hcardpos : 0 < (Fintype.card Ω : ℝ) := by
    obtain ⟨ω, _⟩ := hfinite
    letI : Nonempty Ω := ⟨ω⟩
    exact_mod_cast Fintype.card_pos
  have hcardexp : (Fintype.card Ω : ℝ) ≤ Real.exp η :=
    (Real.log_le_iff_le_exp hcardpos).mp hcard
  have hgap : 0 ≤ M - B - 1 := by linarith
  have hexponent : -η * (M - B - 1) ≤ -(M - B - 1) := by
    nlinarith
  have hexpcompare :
      Real.exp (-η * (M - B - 1)) ≤ Real.exp (-(M - B - 1)) :=
    Real.exp_le_exp.mpr hexponent
  have hpow : (1 + M) ^ r ≤ 1 + M := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
    · simp
      linarith
    · simp
  calc
    weightedTail η E hfinite r M ≤
        (Fintype.card Ω : ℝ) * (1 + M) ^ r *
          Real.exp (-η * (M - B)) := htail
    _ ≤ Real.exp η * (1 + M) ^ r * Real.exp (-η * (M - B)) := by
      gcongr
    _ = (1 + M) ^ r *
        (Real.exp η * Real.exp (-η * (M - B))) := by ring
    _ = (1 + M) ^ r * Real.exp (-η * (M - B - 1)) := by
      rw [← Real.exp_add]
      congr 2
      ring
    _ ≤ (1 + M) * Real.exp (-(M - B - 1)) := by
      exact mul_le_mul hpow hexpcompare (Real.exp_pos _).le (by linarith)
    _ ≤ s := hexponential

/-- The pointwise unnormalised-weight comparison used before
`eq:partition-lower`.  The manuscript uses the weaker factor `1 - 2z`; the
standard inequality `1-z ≤ exp(-z)` gives it immediately. -/
theorem exp_weight_lower_of_drift (η Δ x y A : ℝ)
    (hη : 0 ≤ η) (hΔ : 0 ≤ Δ) (hA : 0 ≤ A)
    (hchange : |y - x| ≤ A * Δ) :
    Real.exp (-η * y) ≥
      Real.exp (-η * x) * (1 - 2 * η * A * Δ) := by
  let z := η * A * Δ
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hdiff : y - x ≤ A * Δ :=
    (le_abs_self (y - x)).trans hchange
  have hexponent : -η * x - z ≤ -η * y := by
    dsimp [z]
    nlinarith
  have hexpmono : Real.exp (-η * x - z) ≤ Real.exp (-η * y) :=
    Real.exp_le_exp.mpr hexponent
  have hone : 1 - 2 * z ≤ Real.exp (-z) := by
    calc
      1 - 2 * z ≤ 1 - z := by linarith
      _ ≤ Real.exp (-z) := Real.one_sub_le_exp_neg z
  calc
    Real.exp (-η * x) * (1 - 2 * η * A * Δ) =
        Real.exp (-η * x) * (1 - 2 * z) := by simp [z, mul_assoc]
    _ ≤ Real.exp (-η * x) * Real.exp (-z) :=
      mul_le_mul_of_nonneg_left hone (Real.exp_pos _).le
    _ = Real.exp (-η * x - z) := by
      rw [← Real.exp_add]
      congr 1
    _ ≤ Real.exp (-η * y) := hexpmono

/-- The first, labelled inequality in `eq:partition-lower`. -/
theorem partition_lower (K : ℕ) (η Δ s M : ℝ)
    (E E' : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤)
    (hη : 1 ≤ η) (hΔ : 0 ≤ Δ) (hs : s = η * Δ)
    (hsmall : s ≤ 1 / (4 * (K * M + 1)))
    (hlocal : LocalEnergyDrift K Δ E E') :
    realPartition η E' / realPartition η E ≥
      ∑ ω ∈ sublevelStates E M,
        probability η E hfinite ω *
          (1 - 2 * η * Δ * driftPolynomial K (finiteEnergy E ω)) := by
  classical
  have hterm : ∀ ω ∈ sublevelStates E M,
      Real.exp (-η * (E ω).toReal) *
          (1 - 2 * η * Δ * driftPolynomial K (finiteEnergy E ω)) ≤
        (rawWeight η E' ω).toReal := by
    intro ω hω
    have hωspec : E ω ≠ ⊤ ∧ (E ω).toReal ≤ M := by
      simpa only [sublevelStates, Finset.mem_filter, Finset.mem_univ, true_and] using hω
    have hdriftsmall :
        Δ ≤ 1 / (4 * ((K : ℝ) * (E ω).toReal + 1)) :=
      sublevel_drift_condition K η Δ s M (E ω).toReal hη hs hΔ hsmall
        ENNReal.toReal_nonneg hωspec.2
    obtain ⟨hωfinite', hchange⟩ := hlocal ω hωspec.1 hdriftsmall
    rw [rawWeight_toReal]
    simp only [hωfinite', ↓reduceIte, finiteEnergy]
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      exp_weight_lower_of_drift η Δ (E ω).toReal (E' ω).toReal
        (driftPolynomial K (E ω).toReal) (zero_le_one.trans hη) hΔ
        (driftPolynomial_nonneg K _ ENNReal.toReal_nonneg) hchange
  have hsubsum :
      (∑ ω ∈ sublevelStates E M,
        Real.exp (-η * (E ω).toReal) *
          (1 - 2 * η * Δ * driftPolynomial K (finiteEnergy E ω))) ≤
        realPartition η E' := by
    rw [realPartition_eq_sum_rawWeight]
    calc
      (∑ ω ∈ sublevelStates E M,
          Real.exp (-η * (E ω).toReal) *
            (1 - 2 * η * Δ * driftPolynomial K (finiteEnergy E ω))) ≤
          ∑ ω ∈ sublevelStates E M, (rawWeight η E' ω).toReal :=
        Finset.sum_le_sum fun ω hω ↦ hterm ω hω
      _ ≤ ∑ ω : Ω, (rawWeight η E' ω).toReal := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.filter_subset _ _
        · intro ω _ _
          exact ENNReal.toReal_nonneg
  have hZpos : 0 < realPartition η E := realPartition_pos η E hfinite
  have hdiv := div_le_div_of_nonneg_right hsubsum hZpos.le
  calc
    (∑ ω ∈ sublevelStates E M,
        probability η E hfinite ω *
          (1 - 2 * η * Δ * driftPolynomial K (finiteEnergy E ω))) =
        (∑ ω ∈ sublevelStates E M,
          Real.exp (-η * (E ω).toReal) *
            (1 - 2 * η * Δ * driftPolynomial K (finiteEnergy E ω))) /
          realPartition η E := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro ω hω
      have hωfinite : E ω ≠ ⊤ := by
        have hωspec : E ω ≠ ⊤ ∧ (E ω).toReal ≤ M := by
          simpa only [sublevelStates, Finset.mem_filter, Finset.mem_univ, true_and] using hω
        exact hωspec.1
      rw [probability_apply_of_finite η E hfinite ω hωfinite]
      ring
    _ ≤ realPartition η E' / realPartition η E := hdiv

/-- The second inequality in `eq:partition-lower`, expressed with
`weightedTail ... 0 M` for the tail probability. -/
theorem partition_lower_by_tail_and_moment (K : ℕ) (η s M : ℝ)
    (E : Ω → ENNReal) (hfinite : ∃ ω, E ω ≠ ⊤)
    (hs : 0 ≤ s) :
    (∑ ω ∈ sublevelStates E M,
        probability η E hfinite ω *
          (1 - 2 * s * driftPolynomial K (finiteEnergy E ω))) ≥
      1 - weightedTail η E hfinite 0 M -
        2 * s * driftMoment η E hfinite K := by
  classical
  have hlowA :
      (∑ ω ∈ sublevelStates E M,
        probability η E hfinite ω *
          driftPolynomial K (finiteEnergy E ω)) ≤
        driftMoment η E hfinite K := by
    rw [driftMoment]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset _ _
    · intro ω _ _
      exact mul_nonneg (probability_nonneg η E hfinite ω)
        (driftPolynomial_nonneg K _ ENNReal.toReal_nonneg)
  have hmass := sum_sublevel_add_tail_probability η E hfinite M
  have hdecomp :
      (∑ ω ∈ sublevelStates E M,
          probability η E hfinite ω *
            (1 - 2 * s * driftPolynomial K (finiteEnergy E ω))) =
        (∑ ω ∈ sublevelStates E M, probability η E hfinite ω) -
          2 * s *
            (∑ ω ∈ sublevelStates E M,
              probability η E hfinite ω *
                driftPolynomial K (finiteEnergy E ω)) := by
    calc
      (∑ ω ∈ sublevelStates E M,
          probability η E hfinite ω *
            (1 - 2 * s * driftPolynomial K (finiteEnergy E ω))) =
          ∑ ω ∈ sublevelStates E M,
            (probability η E hfinite ω -
              (2 * s) *
                (probability η E hfinite ω *
                  driftPolynomial K (finiteEnergy E ω))) := by
            apply Finset.sum_congr rfl
            intro ω _
            ring
      _ = (∑ ω ∈ sublevelStates E M, probability η E hfinite ω) -
          ∑ ω ∈ sublevelStates E M,
            (2 * s) *
              (probability η E hfinite ω *
                driftPolynomial K (finiteEnergy E ω)) := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ ω ∈ sublevelStates E M, probability η E hfinite ω) -
          2 * s *
            (∑ ω ∈ sublevelStates E M,
              probability η E hfinite ω *
                driftPolynomial K (finiteEnergy E ω)) := by
            rw [Finset.mul_sum]
  rw [hdecomp]
  nlinarith

/-- The consequence `Z'/Z ≥ 1 - 3 D s` immediately following
`eq:partition-lower`. -/
theorem partition_ratio_lower (K : ℕ) (η Δ s M D : ℝ)
    (E E' : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤)
    (hη : 1 ≤ η) (hΔ : 0 ≤ Δ) (hs : s = η * Δ)
    (hsmall : s ≤ 1 / (4 * (K * M + 1)))
    (hlocal : LocalEnergyDrift K Δ E E')
    (htail : weightedTail η E hfinite 0 M ≤ s)
    (hmoment : driftMoment η E hfinite K ≤ D)
    (hD : 1 ≤ D) :
    1 - 3 * D * s ≤ realPartition η E' / realPartition η E := by
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hfirst := partition_lower K η Δ s M E E' hfinite
    hη hΔ hs hsmall hlocal
  have hsecond := partition_lower_by_tail_and_moment K η s M E hfinite hs0
  have hsum :
      1 - weightedTail η E hfinite 0 M - 2 * s * driftMoment η E hfinite K ≤
        realPartition η E' / realPartition η E := by
    calc
      1 - weightedTail η E hfinite 0 M -
          2 * s * driftMoment η E hfinite K ≤
          ∑ ω ∈ sublevelStates E M,
            probability η E hfinite ω *
              (1 - 2 * s * driftPolynomial K (finiteEnergy E ω)) := hsecond
      _ = ∑ ω ∈ sublevelStates E M,
            probability η E hfinite ω *
              (1 - 2 * η * Δ * driftPolynomial K (finiteEnergy E ω)) := by
        subst s
        simp only [mul_assoc]
      _ ≤ realPartition η E' / realPartition η E := hfirst
  nlinarith

/-- The elementary logarithmic inequality used in `eq:partition-ratio`. -/
theorem neg_log_one_sub_le_two_mul (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4) :
    -Real.log (1 - a) ≤ 2 * a := by
  have hpos : 0 < 1 - a := by linarith
  have hlog : Real.log (1 - a)⁻¹ ≤ (1 - a)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  have hinv : (1 - a)⁻¹ - 1 = a / (1 - a) := by
    field_simp
    ring
  have hfrac : a / (1 - a) ≤ 2 * a := by
    rw [div_le_iff₀ hpos]
    nlinarith
  rw [Real.log_inv, hinv] at hlog
  exact hlog.trans hfrac

/-- `eq:partition-ratio`, abstracted from the two reciprocal lower bounds. -/
theorem log_partition_ratio_bound (Z Z' D s : ℝ)
    (hZ : 0 < Z) (hZ' : 0 < Z') (hD : 1 ≤ D) (hs : 0 ≤ s)
    (hscale : D * s ≤ 1 / 12)
    (hforward : 1 - 3 * D * s ≤ Z' / Z)
    (hbackward : 1 - 3 * D * s ≤ Z / Z') :
    |Real.log (Z' / Z)| ≤ 6 * D * s := by
  let a := 3 * D * s
  let x := Z' / Z
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha : a ≤ 1 / 4 := by dsimp [a]; linarith
  have hone : 0 < 1 - a := by linarith
  have hx : 0 < x := by dsimp [x]; positivity
  have hloginv := neg_log_one_sub_le_two_mul a ha0 ha
  have hloglower : -2 * a ≤ Real.log x := by
    have hmono : Real.log (1 - a) ≤ Real.log x :=
      Real.log_le_log hone (by simpa [a, x] using hforward)
    linarith
  have hxinverse : x⁻¹ = Z / Z' := by
    dsimp [x]
    field_simp
  have hlogupper : Real.log x ≤ 2 * a := by
    have hmono : Real.log (1 - a) ≤ Real.log x⁻¹ :=
      Real.log_le_log hone (by rw [hxinverse]; exact hbackward)
    rw [Real.log_inv] at hmono
    linarith
  rw [abs_le]
  constructor <;> dsimp [a] at * <;> linarith

/-- `eq:partition-ratio` specialized to the two Gibbs partition functions. -/
theorem partition_ratio (K : ℕ) (η Δ s M D : ℝ)
    (E E' : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (hfinite' : ∃ ω, E' ω ≠ ⊤)
    (hη : 1 ≤ η) (hΔ : 0 ≤ Δ) (hs : s = η * Δ)
    (hsmall : s ≤ 1 / (4 * (K * M + 1)))
    (hlocal : LocalEnergyDrift K Δ E E')
    (hlocal' : LocalEnergyDrift K Δ E' E)
    (htail : weightedTail η E hfinite 0 M ≤ s)
    (htail' : weightedTail η E' hfinite' 0 M ≤ s)
    (hmoment : driftMoment η E hfinite K ≤ D)
    (hmoment' : driftMoment η E' hfinite' K ≤ D)
    (hD : 1 ≤ D) (hscale : D * s ≤ 1 / 12) :
    |Real.log (realPartition η E' / realPartition η E)| ≤ 6 * D * s := by
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hforward := partition_ratio_lower K η Δ s M D E E' hfinite
    hη hΔ hs hsmall hlocal htail hmoment hD
  have hbackward := partition_ratio_lower K η Δ s M D E' E hfinite'
    hη hΔ hs hsmall hlocal' htail' hmoment' hD
  exact log_partition_ratio_bound _ _ D s
    (realPartition_pos η E hfinite) (realPartition_pos η E' hfinite')
    hD hs0 hscale hforward hbackward

/-- The exact log-likelihood-ratio identity used before
`eq:positive-part-bound`. -/
theorem log_probability_ratio_identity (η : ℝ) (E E' : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (hfinite' : ∃ ω, E' ω ≠ ⊤)
    (ω : Ω) (hω : E ω ≠ ⊤) (hω' : E' ω ≠ ⊤) :
    Real.log
        (probability η E hfinite ω / probability η E' hfinite' ω) =
      -η * ((E ω).toReal - (E' ω).toReal) +
        Real.log (realPartition η E' / realPartition η E) := by
  rw [Real.log_div
    (ne_of_gt (probability_pos_of_finite η E hfinite ω hω))
    (ne_of_gt (probability_pos_of_finite η E' hfinite' ω hω'))]
  rw [log_probability_of_finite η E hfinite ω hω,
    log_probability_of_finite η E' hfinite' ω hω']
  rw [Real.log_div
    (ne_of_gt (realPartition_pos η E' hfinite'))
    (ne_of_gt (realPartition_pos η E hfinite))]
  ring

/-- The low-sublevel log-likelihood-ratio bound immediately preceding
`eq:positive-part-bound`. -/
theorem sublevel_log_probability_ratio_bound (K : ℕ)
    (η Δ s M D : ℝ) (E E' : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (hfinite' : ∃ ω, E' ω ≠ ⊤)
    (hη : 1 ≤ η) (hΔ : 0 ≤ Δ) (hs : s = η * Δ)
    (hsmall : s ≤ 1 / (4 * (K * M + 1)))
    (hlocal : LocalEnergyDrift K Δ E E')
    (hpartition :
      |Real.log (realPartition η E' / realPartition η E)| ≤ 6 * D * s)
    (ω : Ω) (hω : ω ∈ sublevelStates E M) :
    |Real.log
        (probability η E hfinite ω / probability η E' hfinite' ω)| ≤
      s * driftPolynomial K (finiteEnergy E ω) + 6 * D * s := by
  have hωspec : E ω ≠ ⊤ ∧ (E ω).toReal ≤ M := by
    simpa only [sublevelStates, Finset.mem_filter, Finset.mem_univ, true_and] using hω
  have hdriftsmall :
      Δ ≤ 1 / (4 * ((K : ℝ) * (E ω).toReal + 1)) :=
    sublevel_drift_condition K η Δ s M (E ω).toReal hη hs hΔ hsmall
      ENNReal.toReal_nonneg hωspec.2
  obtain ⟨hωfinite', hchange⟩ := hlocal ω hωspec.1 hdriftsmall
  rw [log_probability_ratio_identity η E E' hfinite hfinite' ω hωspec.1 hωfinite']
  have hη0 : 0 ≤ η := zero_le_one.trans hη
  have henergy :
      |-η * ((E ω).toReal - (E' ω).toReal)| ≤
        s * driftPolynomial K (finiteEnergy E ω) := by
    calc
      |-η * ((E ω).toReal - (E' ω).toReal)| =
          η * |(E' ω).toReal - (E ω).toReal| := by
        rw [abs_mul, abs_neg, abs_of_nonneg hη0, abs_sub_comm]
      _ ≤ η * (driftPolynomial K (E ω).toReal * Δ) :=
        mul_le_mul_of_nonneg_left hchange hη0
      _ = s * driftPolynomial K (finiteEnergy E ω) := by
        rw [hs]
        simp only [finiteEnergy]
        ring
  exact (abs_add_le _ _).trans (add_le_add henergy hpartition)

@[simp]
theorem positivePart_nonneg (x : ℝ) : 0 ≤ positivePart x := by
  simp [positivePart]

theorem positivePart_sub_eq_zero {p q : ℝ} (hpq : p ≤ q) :
    positivePart (p - q) = 0 := by
  simp [positivePart, sub_nonpos.mpr hpq]

/-- A positive probability difference is controlled by its logarithmic
likelihood ratio.  This slightly strengthens the elementary inequality used
in the manuscript because no `|z| ≤ 1` restriction is needed. -/
theorem positivePart_sub_le_log_ratio (p q L : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hL : 0 ≤ L)
    (hlog : |Real.log (p / q)| ≤ L) :
    positivePart (p - q) ≤ 2 * p * L := by
  by_cases hpq : p ≤ q
  · rw [positivePart_sub_eq_zero hpq]
    positivity
  · have hqp : q < p := lt_of_not_ge hpq
    have hratio : 1 < p / q := (one_lt_div hq).mpr hqp
    have hz : 0 < Real.log (p / q) := Real.log_pos hratio
    have hzL : Real.log (p / q) ≤ L := by
      exact (le_abs_self _).trans hlog
    have hexpid : Real.exp (-Real.log (p / q)) = q / p := by
      rw [Real.exp_neg, Real.exp_log (div_pos hp hq)]
      field_simp
    have hone :
        1 - Real.exp (-Real.log (p / q)) ≤ Real.log (p / q) := by
      linarith [Real.one_sub_le_exp_neg (Real.log (p / q))]
    have hidentity :
        positivePart (p - q) =
          p * (1 - Real.exp (-Real.log (p / q))) := by
      rw [positivePart]
      have hsubpos : 0 ≤ p - q := sub_nonneg.mpr hqp.le
      rw [max_eq_left hsubpos, hexpid]
      field_simp
    rw [hidentity]
    calc
      p * (1 - Real.exp (-Real.log (p / q))) ≤
          p * Real.log (p / q) := mul_le_mul_of_nonneg_left hone hp.le
      _ ≤ p * L := mul_le_mul_of_nonneg_left hzL hp.le
      _ ≤ 2 * p * L := by nlinarith

/-- `eq:positive-part-bound`. -/
theorem positive_part_bound (K : ℕ) (η Δ s M D : ℝ)
    (E E' : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (hfinite' : ∃ ω, E' ω ≠ ⊤)
    (hη : 1 ≤ η) (hΔ : 0 ≤ Δ) (hs : s = η * Δ)
    (hsmall : s ≤ 1 / (4 * (K * M + 1)))
    (hlocal : LocalEnergyDrift K Δ E E')
    (hpartition :
      |Real.log (realPartition η E' / realPartition η E)| ≤ 6 * D * s)
    (hD0 : 0 ≤ D) (ω : Ω) (hω : ω ∈ sublevelStates E M) :
    positivePart
        (probability η E hfinite ω - probability η E' hfinite' ω) ≤
      2 * probability η E hfinite ω * s *
        (driftPolynomial K (finiteEnergy E ω) + 6 * D) := by
  have hωspec : E ω ≠ ⊤ ∧ (E ω).toReal ≤ M := by
    simpa only [sublevelStates, Finset.mem_filter, Finset.mem_univ, true_and] using hω
  have hdriftsmall :
      Δ ≤ 1 / (4 * ((K : ℝ) * (E ω).toReal + 1)) :=
    sublevel_drift_condition K η Δ s M (E ω).toReal hη hs hΔ hsmall
      ENNReal.toReal_nonneg hωspec.2
  have hωfinite' := (hlocal ω hωspec.1 hdriftsmall).1
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hL : 0 ≤ s * (driftPolynomial K (finiteEnergy E ω) + 6 * D) := by
    exact mul_nonneg hs0 (add_nonneg
      (driftPolynomial_nonneg K _ ENNReal.toReal_nonneg) (mul_nonneg (by norm_num) hD0))
  have hlog := sublevel_log_probability_ratio_bound K η Δ s M D E E'
    hfinite hfinite' hη hΔ hs hsmall hlocal hpartition ω hω
  have hlog' :
      |Real.log
        (probability η E hfinite ω / probability η E' hfinite' ω)| ≤
          s * (driftPolynomial K (finiteEnergy E ω) + 6 * D) := by
    calc
      |Real.log
          (probability η E hfinite ω / probability η E' hfinite' ω)| ≤
          s * driftPolynomial K (finiteEnergy E ω) + 6 * D * s := hlog
      _ = s * (driftPolynomial K (finiteEnergy E ω) + 6 * D) := by ring
  have hpos := positivePart_sub_le_log_ratio
    (probability η E hfinite ω) (probability η E' hfinite' ω)
    (s * (driftPolynomial K (finiteEnergy E ω) + 6 * D))
    (probability_pos_of_finite η E hfinite ω hωspec.1)
    (probability_pos_of_finite η E' hfinite' ω hωfinite') hL hlog'
  nlinarith

/-- The expectation-valued sublevel estimate displayed immediately after
`eq:positive-part-bound`.  This keeps the two Gibbs expectations explicit,
before either is replaced by the coarser moment constant. -/
theorem sublevel_energy_weighted_positive_part_expectation_bound
    (K : ℕ) (η Δ s M D : ℝ) (E E' : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (hfinite' : ∃ ω, E' ω ≠ ⊤)
    (hη : 1 ≤ η) (hΔ : 0 ≤ Δ) (hs : s = η * Δ)
    (hsmall : s ≤ 1 / (4 * (K * M + 1)))
    (hlocal : LocalEnergyDrift K Δ E E')
    (hpartition :
      |Real.log (realPartition η E' / realPartition η E)| ≤ 6 * D * s)
    (hD0 : 0 ≤ D) :
    (∑ ω ∈ sublevelStates E M,
        positivePart
            (probability η E hfinite ω - probability η E' hfinite' ω) *
          (1 + finiteEnergy E ω)) ≤
      2 * s *
          (∑ ω : Ω, probability η E hfinite ω *
            ((1 + finiteEnergy E ω) *
              driftPolynomial K (finiteEnergy E ω))) +
        12 * D * s *
          (∑ ω : Ω, probability η E hfinite ω *
            (1 + finiteEnergy E ω)) := by
  classical
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  let r : Ω → ℝ := fun ω ↦
    2 * s * (probability η E hfinite ω *
      ((1 + finiteEnergy E ω) *
        driftPolynomial K (finiteEnergy E ω))) +
    12 * D * s * (probability η E hfinite ω *
      (1 + finiteEnergy E ω))
  have hr0 : ∀ ω, 0 ≤ r ω := by
    intro ω
    dsimp [r]
    have hp := probability_nonneg η E hfinite ω
    have ht : 0 ≤ finiteEnergy E ω := ENNReal.toReal_nonneg
    have hA := driftPolynomial_nonneg K (finiteEnergy E ω)
      ENNReal.toReal_nonneg
    positivity
  have hpoint : ∀ ω ∈ sublevelStates E M,
      positivePart
          (probability η E hfinite ω - probability η E' hfinite' ω) *
        (1 + finiteEnergy E ω) ≤ r ω := by
    intro ω hω
    let p := probability η E hfinite ω
    let t := finiteEnergy E ω
    let A := driftPolynomial K t
    have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
    have hfactor : 0 ≤ 1 + t := by linarith
    have hpos := positive_part_bound K η Δ s M D E E' hfinite hfinite'
      hη hΔ hs hsmall hlocal hpartition hD0 ω hω
    calc
      positivePart
          (probability η E hfinite ω - probability η E' hfinite' ω) *
          (1 + finiteEnergy E ω) ≤
        (2 * p * s * (A + 6 * D)) * (1 + t) := by
          exact mul_le_mul_of_nonneg_right (by simpa [p, t, A] using hpos) hfactor
      _ = r ω := by
        dsimp [r, p, t, A]
        ring
  calc
    (∑ ω ∈ sublevelStates E M,
        positivePart
            (probability η E hfinite ω - probability η E' hfinite' ω) *
          (1 + finiteEnergy E ω)) ≤
        ∑ ω ∈ sublevelStates E M, r ω :=
      Finset.sum_le_sum fun ω hω ↦ hpoint ω hω
    _ ≤ ∑ ω : Ω, r ω := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro ω _ _
        exact hr0 ω
    _ = 2 * s *
          (∑ ω : Ω, probability η E hfinite ω *
            ((1 + finiteEnergy E ω) *
              driftPolynomial K (finiteEnergy E ω))) +
        12 * D * s *
          (∑ ω : Ω, probability η E hfinite ω *
            (1 + finiteEnergy E ω)) := by
      simp only [r, Finset.sum_add_distrib, Finset.mul_sum]

/-- The finite-sublevel/finite-tail decomposition of one directional
weighted discrepancy. -/
theorem weightedPositiveDiscrepancy_split (η M : ℝ)
    (E E' : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (hfinite' : ∃ ω, E' ω ≠ ⊤) :
    weightedPositiveDiscrepancy η E E' hfinite hfinite' =
      (∑ ω ∈ sublevelStates E M,
        positivePart
            (probability η E hfinite ω - probability η E' hfinite' ω) *
          (1 + finiteEnergy E ω)) +
      ∑ ω ∈ tailStates E M,
        positivePart
            (probability η E hfinite ω - probability η E' hfinite' ω) *
          (1 + finiteEnergy E ω) := by
  classical
  let f : Ω → ℝ := fun ω ↦
    positivePart
        (probability η E hfinite ω - probability η E' hfinite' ω) *
      (1 + finiteEnergy E ω)
  have hdisjoint : Disjoint (sublevelStates E M) (tailStates E M) := by
    refine Finset.disjoint_left.mpr ?_
    intro ω hlow htail
    have hlow' : E ω ≠ ⊤ ∧ (E ω).toReal ≤ M := by
      simpa only [sublevelStates, Finset.mem_filter, Finset.mem_univ, true_and] using hlow
    have htail' : E ω ≠ ⊤ ∧ M < (E ω).toReal := by
      simpa only [tailStates, Finset.mem_filter, Finset.mem_univ, true_and] using htail
    exact (not_lt_of_ge hlow'.2) htail'.2
  have hunion :
      sublevelStates E M ∪ tailStates E M =
        Finset.univ.filter fun ω ↦ E ω ≠ ⊤ := by
    ext ω
    simp only [sublevelStates, tailStates, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hfin, _⟩ | ⟨hfin, _⟩) <;> exact hfin
    · intro hfin
      by_cases hle : (E ω).toReal ≤ M
      · exact Or.inl ⟨hfin, hle⟩
      · exact Or.inr ⟨hfin, lt_of_not_ge hle⟩
  have hfinite_sum :
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ E ω ≠ ⊤), f ω =
        ∑ ω : Ω, f ω := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro ω _ hnot
    have htop : E ω = ⊤ := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] using hnot
    dsimp [f]
    rw [probability_apply_of_infinite η E hfinite ω htop]
    rw [positivePart_sub_eq_zero (probability_nonneg η E' hfinite' ω)]
    simp
  unfold weightedPositiveDiscrepancy
  change (∑ ω : Ω, f ω) =
    (∑ ω ∈ sublevelStates E M, f ω) + ∑ ω ∈ tailStates E M, f ω
  rw [← Finset.sum_union hdisjoint, hunion, hfinite_sum]

/-- A one-sided positive discrepancy is at most the original Gibbs mass. -/
theorem positivePart_probability_sub_le (p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) : positivePart (p - q) ≤ p := by
  rw [positivePart, max_le_iff]
  constructor <;> linarith

/-- The tail contribution used in the derivation of
`eq:energy-weighted-positive-part-bound`. -/
theorem weightedPositiveDiscrepancy_tail_le (η M : ℝ)
    (E E' : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (hfinite' : ∃ ω, E' ω ≠ ⊤) :
    (∑ ω ∈ tailStates E M,
        positivePart
            (probability η E hfinite ω - probability η E' hfinite' ω) *
          (1 + finiteEnergy E ω)) ≤
      weightedTail η E hfinite 1 M := by
  rw [weightedTail]
  apply Finset.sum_le_sum
  intro ω _
  have hfactor : 0 ≤ 1 + finiteEnergy E ω := by
    exact add_nonneg zero_le_one ENNReal.toReal_nonneg
  have hpoint := positivePart_probability_sub_le
    (probability η E hfinite ω) (probability η E' hfinite' ω)
    (probability_nonneg η E hfinite ω) (probability_nonneg η E' hfinite' ω)
  simpa only [pow_one] using mul_le_mul_of_nonneg_right hpoint hfactor

/-- The low-sublevel sum obtained by multiplying
`eq:positive-part-bound` by `1+E` and applying `eq:moment-control`. -/
theorem sublevel_energy_weighted_positive_part_bound
    (K : ℕ) (η Δ s M D : ℝ) (E E' : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (hfinite' : ∃ ω, E' ω ≠ ⊤)
    (hη : 1 ≤ η) (hΔ : 0 ≤ Δ) (hs : s = η * Δ)
    (hsmall : s ≤ 1 / (4 * (K * M + 1)))
    (hlocal : LocalEnergyDrift K Δ E E')
    (hpartition :
      |Real.log (realPartition η E' / realPartition η E)| ≤ 6 * D * s)
    (hD : 1 ≤ D)
    (hweightedMoment : weightedDriftMoment η E hfinite K ≤ D) :
    (∑ ω ∈ sublevelStates E M,
        positivePart
            (probability η E hfinite ω - probability η E' hfinite' ω) *
          (1 + finiteEnergy E ω)) ≤
      (2 * D + 12 * D ^ 2) * s := by
  classical
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  let c : ℝ := 2 * s * (1 + 6 * D)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpoint : ∀ ω ∈ sublevelStates E M,
      positivePart
          (probability η E hfinite ω - probability η E' hfinite' ω) *
        (1 + finiteEnergy E ω) ≤
      c * (probability η E hfinite ω *
        ((1 + finiteEnergy E ω) *
          (1 + driftPolynomial K (finiteEnergy E ω)))) := by
    intro ω hω
    let A := driftPolynomial K (finiteEnergy E ω)
    let p := probability η E hfinite ω
    let t := finiteEnergy E ω
    have hA : 0 ≤ A := driftPolynomial_nonneg K _ ENNReal.toReal_nonneg
    have ht : 0 ≤ t := ENNReal.toReal_nonneg
    have hp : 0 ≤ p := probability_nonneg η E hfinite ω
    have hpos := positive_part_bound K η Δ s M D E E' hfinite hfinite'
      hη hΔ hs hsmall hlocal hpartition hD0 ω hω
    have hpoly : A + 6 * D ≤ (1 + 6 * D) * (1 + A) := by
      nlinarith
    have hfactor : 0 ≤ 1 + t := by linarith
    have hposweighted :
        positivePart
            (probability η E hfinite ω - probability η E' hfinite' ω) *
          (1 + t) ≤
        (2 * p * s * (A + 6 * D)) * (1 + t) :=
      mul_le_mul_of_nonneg_right (by simpa [A, p] using hpos) hfactor
    calc
      positivePart
          (probability η E hfinite ω - probability η E' hfinite' ω) *
          (1 + finiteEnergy E ω) ≤
          (2 * p * s * (A + 6 * D)) * (1 + t) := by
        simpa [t] using hposweighted
      _ ≤ (2 * p * s * ((1 + 6 * D) * (1 + A))) * (1 + t) := by
        gcongr
      _ = c * (probability η E hfinite ω *
          ((1 + finiteEnergy E ω) *
            (1 + driftPolynomial K (finiteEnergy E ω)))) := by
        simp only [c, A, p, t]
        ring
  have hsum :
      (∑ ω ∈ sublevelStates E M,
        positivePart
            (probability η E hfinite ω - probability η E' hfinite' ω) *
          (1 + finiteEnergy E ω)) ≤
        c * weightedDriftMoment η E hfinite K := by
    calc
      (∑ ω ∈ sublevelStates E M,
          positivePart
              (probability η E hfinite ω - probability η E' hfinite' ω) *
            (1 + finiteEnergy E ω)) ≤
          ∑ ω ∈ sublevelStates E M,
            c * (probability η E hfinite ω *
              ((1 + finiteEnergy E ω) *
                (1 + driftPolynomial K (finiteEnergy E ω)))) :=
        Finset.sum_le_sum fun ω hω ↦ hpoint ω hω
      _ ≤ ∑ ω : Ω,
            c * (probability η E hfinite ω *
              ((1 + finiteEnergy E ω) *
                (1 + driftPolynomial K (finiteEnergy E ω)))) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.filter_subset _ _
        · intro ω _ _
          exact mul_nonneg hc (mul_nonneg
            (probability_nonneg η E hfinite ω)
            (mul_nonneg (add_nonneg zero_le_one ENNReal.toReal_nonneg)
              (add_nonneg zero_le_one
                (driftPolynomial_nonneg K _ ENNReal.toReal_nonneg))))
      _ = c * weightedDriftMoment η E hfinite K := by
        rw [weightedDriftMoment, Finset.mul_sum]
  calc
    (∑ ω ∈ sublevelStates E M,
        positivePart
            (probability η E hfinite ω - probability η E' hfinite' ω) *
          (1 + finiteEnergy E ω)) ≤
        c * weightedDriftMoment η E hfinite K := hsum
    _ ≤ c * D := mul_le_mul_of_nonneg_left hweightedMoment hc
    _ = (2 * D + 12 * D ^ 2) * s := by
      dsimp [c]
      ring

/-- One directional half of
`eq:energy-weighted-positive-part-bound`. -/
theorem energy_weighted_positive_part_bound_one_sided
    (K : ℕ) (η Δ s M D : ℝ) (E E' : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (hfinite' : ∃ ω, E' ω ≠ ⊤)
    (hη : 1 ≤ η) (hΔ : 0 ≤ Δ) (hs : s = η * Δ)
    (hsmall : s ≤ 1 / (4 * (K * M + 1)))
    (hlocal : LocalEnergyDrift K Δ E E')
    (hpartition :
      |Real.log (realPartition η E' / realPartition η E)| ≤ 6 * D * s)
    (hD : 1 ≤ D)
    (hweightedMoment : weightedDriftMoment η E hfinite K ≤ D)
    (htail : weightedTail η E hfinite 1 M ≤ s) :
    weightedPositiveDiscrepancy η E E' hfinite hfinite' ≤
      (1 + 2 * D + 12 * D ^ 2) * s := by
  rw [weightedPositiveDiscrepancy_split η M E E' hfinite hfinite']
  have hlow := sublevel_energy_weighted_positive_part_bound
    K η Δ s M D E E' hfinite hfinite' hη hΔ hs hsmall hlocal
      hpartition hD hweightedMoment
  have htail' := weightedPositiveDiscrepancy_tail_le η M E E' hfinite hfinite'
  nlinarith

/-- An explicit admissible `C_{K,B}` in
`eq:energy-weighted-positive-part-bound`. -/
def weightedStabilityConstant (K : ℕ) (B : ℝ) : ℝ :=
  let D := momentControlConstant K B
  2 * (1 + 2 * D + 12 * D ^ 2)

theorem weightedStabilityConstant_pos (K : ℕ) (B : ℝ) :
    0 < weightedStabilityConstant K B := by
  have hD := one_le_momentControlConstant K B
  simp only [weightedStabilityConstant]
  positivity

/-- A deliberately coarse explicit cutoff threshold.  The numerical factor
comes from the fourth-order lower bound `x^4 / 4! ≤ exp x`. -/
def stabilityCutoffTarget (K : ℕ) (B : ℝ) : ℝ :=
  max (B + 3) (max (2 * (B + 1)) (49152 * K))

/-- The manuscript cutoff `M=(64 K s)^{-1/2}`. -/
def stabilityCutoff (K : ℕ) (s : ℝ) : ℝ :=
  (Real.sqrt (64 * K * s))⁻¹

/-- An explicit positive choice of `ν_{K,B}`. -/
def weightedStabilityThreshold (K : ℕ) (B : ℝ) : ℝ :=
  let D := momentControlConstant K B
  let T := stabilityCutoffTarget K B
  min (1 / (64 * K * T ^ 2))
    (min (1 / (12 * D)) (min (1 / (64 * K)) (1 / 8)))

theorem stabilityCutoffTarget_pos (K : ℕ) (B : ℝ)
    (hB : 0 ≤ B) : 0 < stabilityCutoffTarget K B := by
  unfold stabilityCutoffTarget
  have : 0 < B + 3 := by linarith
  exact this.trans_le (le_max_left _ _)

theorem weightedStabilityThreshold_pos (K : ℕ) (B : ℝ)
    (hK : 1 ≤ K) (hB : 0 ≤ B) :
    0 < weightedStabilityThreshold K B := by
  have hKreal : (0 : ℝ) < K := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hT := stabilityCutoffTarget_pos K B hB
  have hD : (0 : ℝ) < momentControlConstant K B :=
    zero_lt_one.trans_le (one_le_momentControlConstant K B)
  simp only [weightedStabilityThreshold]
  positivity

/-- The cutoff identity `64 K s M²=1`. -/
theorem stabilityCutoff_sq (K : ℕ) (s : ℝ)
    (hK : 1 ≤ K) (hs : 0 < s) :
    64 * K * s * stabilityCutoff K s ^ 2 = 1 := by
  have hKreal : (0 : ℝ) < K := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hx : 0 < (64 : ℝ) * K * s := by positivity
  unfold stabilityCutoff
  field_simp [ne_of_gt (Real.sqrt_pos.2 hx)]
  exact (Real.sq_sqrt hx.le).symm

theorem stabilityCutoff_pos (K : ℕ) (s : ℝ)
    (hK : 1 ≤ K) (hs : 0 < s) : 0 < stabilityCutoff K s := by
  have hKreal : (0 : ℝ) < K := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  unfold stabilityCutoff
  positivity

/-- A polynomial proof of the exponential condition in
`eq:smallness-conditions`; no asymptotic oracle is used. -/
theorem exponential_tail_of_large_cutoff (K : ℕ) (B s M : ℝ)
    (hK : 1 ≤ K) (hB : 0 ≤ B) (hM : 0 < M)
    (hcutoff : 64 * K * s * M ^ 2 = 1)
    (hMB : 2 * (B + 1) ≤ M) (hMK : 49152 * K ≤ M) :
    (1 + M) * Real.exp (-(M - B - 1)) ≤ s := by
  have hKreal : (0 : ℝ) < K := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  let x := M - B - 1
  have hx : 0 ≤ x := by dsimp [x]; nlinarith
  have hxM : M / 2 ≤ x := by dsimp [x]; nlinarith
  have hM1 : 1 ≤ M := by nlinarith
  have hxpow : (M / 2) ^ 4 ≤ x ^ 4 := by
    exact pow_le_pow_left₀ (by positivity) hxM 4
  have hexppow : x ^ 4 / 24 ≤ Real.exp x := by
    simpa using Real.pow_div_factorial_le_exp x hx 4
  have hMpow : M ^ 4 / 384 ≤ x ^ 4 / 24 := by
    nlinarith
  have hexpM : M ^ 4 / 384 ≤ Real.exp x := hMpow.trans hexppow
  have hlinear : 128 * K ≤ M / 384 := by
    nlinarith
  have hM3 : 0 ≤ M ^ 3 := by positivity
  have hpoly : 128 * K * M ^ 3 ≤ M ^ 4 / 384 := by
    have := mul_le_mul_of_nonneg_right hlinear hM3
    nlinarith
  have honeM : 1 + M ≤ 2 * M := by linarith
  have htransport :
      64 * K * M ^ 2 * (1 + M) ≤ 128 * K * M ^ 3 := by
    have hnonneg : 0 ≤ 64 * (K : ℝ) * M ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left honeM hnonneg
    nlinarith
  have hdenexp :
      64 * K * M ^ 2 * (1 + M) ≤ Real.exp x :=
    htransport.trans (hpoly.trans hexpM)
  have hden : 0 < 64 * (K : ℝ) * M ^ 2 := by positivity
  have hratio : (1 + M) / Real.exp x ≤ 1 / (64 * K * M ^ 2) := by
    rw [div_le_div_iff₀ (Real.exp_pos x) hden]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hdenexp
  have hsratio : 1 / (64 * K * M ^ 2) = s := by
    apply (div_eq_iff hden.ne').mpr
    nlinarith [hcutoff]
  rw [Real.exp_neg]
  change (1 + M) / Real.exp x ≤ s
  rw [← hsratio]
  exact hratio

/-- The explicit threshold satisfies all of `eq:smallness-conditions`. -/
theorem stabilitySmallness_of_le_threshold (K : ℕ) (B s : ℝ)
    (hK : 1 ≤ K) (hB : 0 ≤ B) (hs : 0 < s)
    (hsν : s ≤ weightedStabilityThreshold K B) :
    StabilitySmallness K B (momentControlConstant K B) s
      (stabilityCutoff K s) := by
  let D := momentControlConstant K B
  let T := stabilityCutoffTarget K B
  let M := stabilityCutoff K s
  have hD : 1 ≤ D := one_le_momentControlConstant K B
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hT : 0 < T := stabilityCutoffTarget_pos K B hB
  have hM : 0 < M := stabilityCutoff_pos K s hK hs
  have hcutoff : 64 * K * s * M ^ 2 = 1 := stabilityCutoff_sq K s hK hs
  change s ≤ min (1 / (64 * K * T ^ 2))
    (min (1 / (12 * D)) (min (1 / (64 * K)) (1 / 8))) at hsν
  have hsT : s ≤ 1 / (64 * K * T ^ 2) := hsν.trans (min_le_left _ _)
  have hsD : s ≤ 1 / (12 * D) :=
    hsν.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsK : s ≤ 1 / (64 * K) :=
    hsν.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hs8 : s ≤ 1 / 8 :=
    hsν.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hKreal : (0 : ℝ) < K := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hdenT : 0 < 64 * (K : ℝ) * T ^ 2 := by positivity
  have hxT : 64 * (K : ℝ) * s * T ^ 2 ≤ 1 := by
    have := (le_div_iff₀ hdenT).mp hsT
    nlinarith
  have hMT : T ≤ M := by
    by_contra hnot
    have hMT' : M < T := lt_of_not_ge hnot
    have hsq : M ^ 2 < T ^ 2 := by nlinarith
    have hx : 0 < 64 * (K : ℝ) * s := by positivity
    have hstrict := mul_lt_mul_of_pos_left hsq hx
    nlinarith [hcutoff, hxT]
  have hTB : B + 3 ≤ T := by
    dsimp [T, stabilityCutoffTarget]
    exact le_max_left _ _
  have hTMB : 2 * (B + 1) ≤ T := by
    dsimp [T, stabilityCutoffTarget]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hTMK : 49152 * K ≤ T := by
    dsimp [T, stabilityCutoffTarget]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have henergy : B + 3 ≤ M := hTB.trans hMT
  have hMB : 2 * (B + 1) ≤ M := hTMB.trans hMT
  have hMK : 49152 * K ≤ M := hTMK.trans hMT
  have hdenK : 0 < 64 * (K : ℝ) := by positivity
  have hKs : (K : ℝ) * s ≤ 1 / 64 := by
    have := (le_div_iff₀ hdenK).mp hsK
    nlinarith
  have hKsM : (K : ℝ) * s * M ^ 2 = 1 / 64 := by
    nlinarith [hcutoff]
  let a : ℝ := K * s * M
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hasq : a ^ 2 = ((K : ℝ) * s) * ((K : ℝ) * s * M ^ 2) := by
    dsimp [a]
    ring
  have hasqle : a ^ 2 ≤ 1 / 4096 := by
    rw [hasq, hKsM]
    nlinarith
  have ha : a ≤ 1 / 8 := by nlinarith
  have hdriftmul : s * ((K : ℝ) * M + 1) ≤ 1 / 4 := by
    dsimp [a] at ha
    nlinarith
  have hdendrift : 0 < 4 * ((K : ℝ) * M + 1) := by positivity
  have hdrift : s ≤ 1 / (4 * ((K : ℝ) * M + 1)) := by
    rw [le_div_iff₀ hdendrift]
    nlinarith
  have hdenD : 0 < 12 * D := by positivity
  have hmoment : D * s ≤ 1 / 12 := by
    have := (le_div_iff₀ hdenD).mp hsD
    nlinarith
  have hexponential : (1 + M) * Real.exp (-(M - B - 1)) ≤ s :=
    exponential_tail_of_large_cutoff K B s M hK hB hM hcutoff hMB hMK
  change StabilitySmallness K B D s M
  exact
    { cutoff_sq := hcutoff
      cutoff_pos := hM
      energy_cutoff := henergy
      drift_cutoff := hdrift
      exponential_tail := hexponential
      moment_scale := hmoment }

/-- `eq:sublevel-weight-control` as a direct consequence of the bundled
`eq:smallness-conditions` and the cutoff identity. -/
theorem smallness_sublevel_weight_control (K : ℕ) (B D s M t : ℝ)
    (hK : 1 ≤ K) (hs : 0 < s) (hB : 0 ≤ B)
    (hsmall : StabilitySmallness K B D s M)
    (ht0 : 0 ≤ t) (htM : t ≤ M) :
    s * driftPolynomial K t ≤ 1 / 4 := by
  have hM : 1 ≤ M := by linarith [hsmall.energy_cutoff]
  exact sublevel_weight_control K s M t hK hs hM hsmall.cutoff_sq ht0 htM

/-- `eq:energy-weighted-positive-part-bound`, conditional only on the four
smallness properties at the manuscript cutoff.  The theorem below constructs
such a cutoff uniformly for all sufficiently small `s`. -/
theorem energy_dependent_weighted_gibbs_stability_of_smallness
    (K : ℕ) (B η Δ s M : ℝ) (E E' : Ω → ENNReal)
    (hK : 1 ≤ K) (hB0 : 0 ≤ B) (hη : 1 ≤ η) (hΔ : 0 ≤ Δ)
    (hs : s = η * Δ)
    (hfinite : ∃ ω, E ω ≠ ⊤) (hfinite' : ∃ ω, E' ω ≠ ⊤)
    (hB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B)
    (hB' : ∃ ω, E' ω ≠ ⊤ ∧ (E' ω).toReal ≤ B)
    (hcard : Real.log (Fintype.card Ω) ≤ η)
    (hlocal : LocalEnergyDrift K Δ E E')
    (hlocal' : LocalEnergyDrift K Δ E' E)
    (hsmall : StabilitySmallness K B (momentControlConstant K B) s M) :
    weightedPositiveDiscrepancy η E E' hfinite hfinite' +
        weightedPositiveDiscrepancy η E' E hfinite' hfinite ≤
      weightedStabilityConstant K B * s := by
  let D := momentControlConstant K B
  have hD : 1 ≤ D := one_le_momentControlConstant K B
  have hmom := gibbs_moment_control η B K E hK hη hB0 hfinite hB hcard
  have hmom' := gibbs_moment_control η B K E' hK hη hB0 hfinite' hB' hcard
  have htail0 := tail_control η B s M 0 E hη hB0 hfinite hB hcard
    (by omega) hsmall.energy_cutoff hsmall.exponential_tail
  have htail0' := tail_control η B s M 0 E' hη hB0 hfinite' hB' hcard
    (by omega) hsmall.energy_cutoff hsmall.exponential_tail
  have htail1 := tail_control η B s M 1 E hη hB0 hfinite hB hcard
    (by omega) hsmall.energy_cutoff hsmall.exponential_tail
  have htail1' := tail_control η B s M 1 E' hη hB0 hfinite' hB' hcard
    (by omega) hsmall.energy_cutoff hsmall.exponential_tail
  have hpart := partition_ratio K η Δ s M D E E' hfinite hfinite'
    hη hΔ hs hsmall.drift_cutoff hlocal hlocal' htail0 htail0'
      hmom.1 hmom'.1 hD hsmall.moment_scale
  have hone := energy_weighted_positive_part_bound_one_sided
    K η Δ s M D E E' hfinite hfinite' hη hΔ hs hsmall.drift_cutoff
      hlocal hpart hD hmom.2 htail1
  have hpart' :
      |Real.log (realPartition η E / realPartition η E')| ≤ 6 * D * s := by
    have hZ := realPartition_pos η E hfinite
    have hZ' := realPartition_pos η E' hfinite'
    have hinv : realPartition η E / realPartition η E' =
        (realPartition η E' / realPartition η E)⁻¹ := by
      field_simp
    rw [hinv, Real.log_inv, abs_neg]
    exact hpart
  have hone' := energy_weighted_positive_part_bound_one_sided
    K η Δ s M D E' E hfinite' hfinite hη hΔ hs hsmall.drift_cutoff
      hlocal' hpart' hD hmom'.2 htail1'
  simp only [weightedStabilityConstant]
  dsimp [D] at *
  nlinarith

/-- `lem:energy-dependent-gibbs` and
`eq:energy-weighted-positive-part-bound`, with explicit constants
`weightedStabilityThreshold K B` and `weightedStabilityConstant K B`.
Both constants depend only on `K` and `B`. -/
theorem energyDependentWeightedGibbsStability
    (K : ℕ) (B η Δ : ℝ) (E E' : Ω → ENNReal)
    (hK : 1 ≤ K) (hB0 : 0 ≤ B) (hη : 1 ≤ η)
    (hΔ : Δ ∈ Ioc (0 : ℝ) 1)
    (hfinite : ∃ ω, E ω ≠ ⊤) (hfinite' : ∃ ω, E' ω ≠ ⊤)
    (hB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B)
    (hB' : ∃ ω, E' ω ≠ ⊤ ∧ (E' ω).toReal ≤ B)
    (hcard : Real.log (Fintype.card Ω) ≤ η)
    (hscale : η * Δ ≤ weightedStabilityThreshold K B)
    (hlocal : LocalEnergyDrift K Δ E E')
    (hlocal' : LocalEnergyDrift K Δ E' E) :
    weightedPositiveDiscrepancy η E E' hfinite hfinite' +
        weightedPositiveDiscrepancy η E' E hfinite' hfinite ≤
      weightedStabilityConstant K B * η * Δ := by
  let s := η * Δ
  let M := stabilityCutoff K s
  have hηpos : 0 < η := zero_lt_one.trans_le hη
  have hs : 0 < s := by exact mul_pos hηpos hΔ.1
  have hsmall :
      StabilitySmallness K B (momentControlConstant K B) s M :=
    stabilitySmallness_of_le_threshold K B s hK hB0 hs (by simpa [s] using hscale)
  have hbound := energy_dependent_weighted_gibbs_stability_of_smallness
    K B η Δ s M E E' hK hB0 hη hΔ.1.le rfl hfinite hfinite'
      hB hB' hcard hlocal hlocal' hsmall
  simpa [s, mul_assoc] using hbound

end

end MetricVoting.Gibbs


