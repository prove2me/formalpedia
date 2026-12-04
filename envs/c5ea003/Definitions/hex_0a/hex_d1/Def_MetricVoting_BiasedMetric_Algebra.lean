-- Prove2me | Definitions.hex_0a.hex_d1.Def_MetricVoting_BiasedMetric_Algebra
-- name    : MetricVoting_BiasedMetric_Algebra
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:31:16.732641+00:00
-- url     : https://prove2.me/theorems/0ad1f48e-5778-5754-9a06-cfe48f7fa6f0
-- title:
--   Algebraic core of biased-metric denominator estimates
-- statement:
--   The threshold and preference arguments produce the coverage inequality.  This
--   module isolates the extended-ratio arithmetic that converts it into the
--   explicit denominator bound used in the manuscript.

import Definitions.hex_a7.hex_ba.Def_MetricVoting_SocialChoice_Metric

/-!
# Algebraic core of biased-metric denominator estimates

The threshold and preference arguments produce the coverage inequality.  This
module isolates the extended-ratio arithmetic that converts it into the
explicit denominator bound used in the manuscript.
-/

set_option autoImplicit false

namespace MetricVoting.BiasedMetric

open scoped ENNReal

/-- The cross-multiplied inequality displayed in the proof of
`lem:denominator-lower-bound`: once `L / R ≤ D` is interpreted with the
extended-ratio convention, the coverage inequality gives
`w / 2 ≤ (D + w) R`. -/
theorem denominatorCoverage_crossMultiplied
    (D L R w : ℝ)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (hw : 0 < w)
    (hcoverage : w / 2 ≤ L + w * R)
    (hratio : extendedRatio L R ≤ ENNReal.ofReal D) :
    w / 2 ≤ (D + w) * R := by
  have hRpos : 0 < R := by
    by_contra hnot
    have hReq : R = 0 := le_antisymm (le_of_not_gt hnot) hR
    have hLpos : 0 < L := by
      rw [hReq, mul_zero, add_zero] at hcoverage
      linarith
    have htop : extendedRatio L R = ⊤ := by
      rw [hReq]
      exact extendedRatio_pos_zero hLpos
    rw [htop] at hratio
    exact (ENNReal.not_top_le_coe hratio).elim
  have hLratio : L ≤ D * R := by
    rw [extendedRatio_of_pos_denominator hRpos] at hratio
    have hquotient : L / R ≤ D :=
      (ENNReal.ofReal_le_ofReal_iff hD).mp hratio
    exact (div_le_iff₀ hRpos).mp hquotient
  calc
    w / 2 ≤ L + w * R := hcoverage
    _ ≤ D * R + w * R := add_le_add hLratio le_rfl
    _ = (D + w) * R := by ring

/-- Arithmetic core of `lem:denominator-lower-bound`.  The assumptions
`w ≥ 1/K` and `L + wR ≥ w/2` are respectively the list-support mass and
coverage conclusions proved before the quotient calculation. -/
theorem denominatorLowerBoundAlgebra
    (K : ℕ) (D L R w : ℝ)
    (hK : 1 ≤ K) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hw : 1 / (K : ℝ) ≤ w)
    (hcoverage : w / 2 ≤ L + w * R)
    (hratio : extendedRatio L R ≤ ENNReal.ofReal D) :
    1 / (2 * ((K : ℝ) * D + 1)) ≤ R := by
  have hKreal : (0 : ℝ) < K := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hwpos : 0 < w := (div_pos zero_lt_one hKreal).trans_le hw
  have hRpos : 0 < R := by
    by_contra hnot
    have hReq : R = 0 := le_antisymm (le_of_not_gt hnot) hR
    have hLpos : 0 < L := by
      rw [hReq, mul_zero, add_zero] at hcoverage
      linarith
    have htop : extendedRatio L R = ⊤ := by
      rw [hReq]
      exact extendedRatio_pos_zero hLpos
    rw [htop] at hratio
    exact (ENNReal.not_top_le_coe hratio).elim
  have hLratio : L ≤ D * R := by
    rw [extendedRatio_of_pos_denominator hRpos] at hratio
    have hquotient : L / R ≤ D :=
      (ENNReal.ofReal_le_ofReal_iff hD).mp hratio
    exact (div_le_iff₀ hRpos).mp hquotient
  have hKw : 1 ≤ (K : ℝ) * w := by
    have := (div_le_iff₀ hKreal).mp hw
    simpa [mul_comm] using this
  have hcoeff : D + w ≤ w * ((K : ℝ) * D + 1) := by
    have hDscale : D ≤ ((K : ℝ) * w) * D :=
      by simpa using mul_le_mul_of_nonneg_right hKw hD
    nlinarith
  have hcovered : w / 2 ≤ w * (((K : ℝ) * D + 1) * R) := by
    calc
      w / 2 ≤ L + w * R := hcoverage
      _ ≤ D * R + w * R := add_le_add hLratio le_rfl
      _ = (D + w) * R := by ring
      _ ≤ (w * ((K : ℝ) * D + 1)) * R :=
        mul_le_mul_of_nonneg_right hcoeff hR
      _ = w * (((K : ℝ) * D + 1) * R) := by ring
  have hhalf : (1 : ℝ) / 2 ≤ ((K : ℝ) * D + 1) * R := by
    have hcancel : w * ((1 : ℝ) / 2) ≤
        w * (((K : ℝ) * D + 1) * R) := by
      simpa [mul_div_assoc] using hcovered
    exact le_of_mul_le_mul_left hcancel hwpos
  have hdenom : 0 < 2 * ((K : ℝ) * D + 1) := by positivity
  apply (div_le_iff₀ hdenom).2
  nlinarith

/-- Quotient perturbation with an abstract positive denominator floor. -/
theorem ratioPerturbationAlgebra
    (Λ L R L' R' Δ r₀ : ℝ)
    (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hR₀ : 0 < r₀)
    (hRfloor : r₀ ≤ R) (hLratio : L ≤ Λ * R)
    (hΔ : 0 ≤ Δ) (hsmall : Δ ≤ r₀ / 2)
    (hLdrift : |L' - L| ≤ Δ) (hRdrift : |R' - R| ≤ Δ) :
    0 < R' ∧
      |L' / R' - L / R| ≤ 2 * (Λ + 1) * Δ / r₀ := by
  have hR : 0 < R := hR₀.trans_le hRfloor
  have hRlower : r₀ / 2 ≤ R' := by
    have hdiff : R - R' ≤ Δ := by
      have := (le_abs_self (R - R')).trans (by simpa [abs_sub_comm] using hRdrift)
      exact this
    linarith
  have hR' : 0 < R' := (half_pos hR₀).trans_le hRlower
  have hdecomp :
      L' / R' - L / R =
        (L' - L) / R' + L * (R - R') / (R * R') := by
    field_simp [hR.ne', hR'.ne']
    ring
  have hfirst : |(L' - L) / R'| ≤ 2 * Δ / r₀ := by
    rw [abs_div, abs_of_pos hR']
    calc
      |L' - L| / R' ≤ Δ / R' :=
        div_le_div_of_nonneg_right hLdrift hR'.le
      _ ≤ Δ / (r₀ / 2) :=
        div_le_div_of_nonneg_left hΔ (half_pos hR₀) hRlower
      _ = 2 * Δ / r₀ := by field_simp [hR₀.ne']
  have hRdrift' : |R - R'| ≤ Δ := by simpa [abs_sub_comm] using hRdrift
  have hproduct : L * |R - R'| ≤ (Λ * R) * Δ := by
    exact mul_le_mul hLratio hRdrift' (abs_nonneg _) (mul_nonneg hΛ hR.le)
  have hsecond : |L * (R - R') / (R * R')| ≤ 2 * Λ * Δ / r₀ := by
    rw [abs_div, abs_mul L (R - R'), abs_of_nonneg hL,
      abs_mul R R', abs_of_pos hR, abs_of_pos hR']
    calc
      L * |R - R'| / (R * R') ≤ (Λ * R) * Δ / (R * R') :=
        div_le_div_of_nonneg_right hproduct (mul_pos hR hR').le
      _ = (Λ * Δ) / R' := by field_simp [hR.ne']
      _ ≤ (Λ * Δ) / (r₀ / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg hΛ hΔ) (half_pos hR₀) hRlower
      _ = 2 * Λ * Δ / r₀ := by field_simp [hR₀.ne']
  refine ⟨hR', ?_⟩
  rw [hdecomp]
  calc
    |(L' - L) / R' + L * (R - R') / (R * R')| ≤
        |(L' - L) / R'| + |L * (R - R') / (R * R')| := abs_add_le _ _
    _ ≤ 2 * Δ / r₀ + 2 * Λ * Δ / r₀ := add_le_add hfirst hsecond
    _ = 2 * (Λ + 1) * Δ / r₀ := by ring

/-- The two drift consequences displayed immediately before the quotient
calculation in `prop:local-profile-ratio-change`.  The first two conjuncts
spell out the chain `R' ≥ R - Δ ≥ r₀ / 2`; the last is `L' ≤ L + Δ`. -/
theorem ratioPerturbation_displayDriftBounds
    (L R L' R' Δ r₀ : ℝ)
    (hRfloor : r₀ ≤ R) (hsmall : Δ ≤ r₀ / 2)
    (hLdrift : |L' - L| ≤ Δ) (hRdrift : |R' - R| ≤ Δ) :
    R - Δ ≤ R' ∧ r₀ / 2 ≤ R - Δ ∧ L' ≤ L + Δ := by
  have hRdiff : R - R' ≤ Δ := by
    exact (le_abs_self (R - R')).trans (by simpa [abs_sub_comm] using hRdrift)
  have hLdiff : L' - L ≤ Δ :=
    (le_abs_self (L' - L)).trans hLdrift
  constructor
  · linarith
  · constructor <;> linarith

/-- The explicit specialization used in
`prop:local-profile-ratio-change`, whose right-hand side is
`A_K(Λ) Δ = 4(Λ+1)(KΛ+1)Δ`. -/
theorem ratioPerturbationWithListDenominator
    (K : ℕ) (Λ L R L' R' Δ : ℝ)
    (hK : 1 ≤ K) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L)
    (hRfloor : 1 / (2 * ((K : ℝ) * Λ + 1)) ≤ R)
    (hLratio : L ≤ Λ * R) (hΔ : 0 ≤ Δ)
    (hsmall : Δ ≤ 1 / (4 * ((K : ℝ) * Λ + 1)))
    (hLdrift : |L' - L| ≤ Δ) (hRdrift : |R' - R| ≤ Δ) :
    0 < R' ∧
      |L' / R' - L / R| ≤
        4 * (Λ + 1) * ((K : ℝ) * Λ + 1) * Δ := by
  have hpositive : 0 < (2 : ℝ) * ((K : ℝ) * Λ + 1) := by positivity
  have hr₀ : 0 < 1 / (2 * ((K : ℝ) * Λ + 1)) := one_div_pos.mpr hpositive
  have hsmall' : Δ ≤ (1 / (2 * ((K : ℝ) * Λ + 1))) / 2 := by
    have hbase : (0 : ℝ) < (K : ℝ) * Λ + 1 := by positivity
    convert hsmall using 1
    field_simp [hbase.ne']
    norm_num
  have h := ratioPerturbationAlgebra Λ L R L' R' Δ
    (1 / (2 * ((K : ℝ) * Λ + 1)))
    hΛ hL hr₀ hRfloor hLratio hΔ hsmall' hLdrift hRdrift
  refine ⟨h.1, h.2.trans_eq ?_⟩
  field_simp [hpositive.ne']
  ring

end MetricVoting.BiasedMetric


