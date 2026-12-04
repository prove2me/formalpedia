-- Prove2me | Definitions.hex_84.hex_c2.Def_MetricVoting_Upstream_NumericDisplayClaims
-- name    : MetricVoting_Upstream_NumericDisplayClaims
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:10:09.338974+00:00
-- url     : https://prove2.me/theorems/84c27f13-4e6f-586c-a937-f799a4298672
-- title:
--   Certified numerical displays from the bounded-randomness appendix
-- statement:
--   The decimal statements below are interval theorems, not floating-point
--   computations.  The logarithm is enclosed by the rational atanh series from
--   `MetricVoting.Computation.ExpLog`, and all remaining arithmetic is exact.

import Definitions.hex_06.hex_d9.Def_MetricVoting_Computation_ExpLog
import Definitions.hex_de.hex_fe.Def_MetricVoting_Upstream_RationalRounding

/-!
# Certified numerical displays from the bounded-randomness appendix

The decimal statements below are interval theorems, not floating-point
computations.  The logarithm is enclosed by the rational atanh series from
`MetricVoting.Computation.ExpLog`, and all remaining arithmetic is exact.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

noncomputable section

private def boundedRandomnessLTightLower : ℝ :=
  9196371924349817 / 100000000000000000

private def boundedRandomnessLTightUpper : ℝ :=
  459818596217491 / 5000000000000000

/-- A tight rational enclosure of `L₁₁`, obtained from 30 terms of the
certified atanh series for `log (11 / 4)`. -/
theorem boundedRandomnessL_tight_mem :
    boundedRandomnessL ∈ Set.Ioo
      boundedRandomnessLTightLower boundedRandomnessLTightUpper := by
  have hlog := Computation.log_mem_interval (11 / 4 : ℚ) 30 (by norm_num)
  norm_num at hlog
  constructor
  · unfold boundedRandomnessL
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 11)]
    calc
      boundedRandomnessLTightLower * 11 <
          ((Computation.logInterval (11 / 4 : ℚ) 30).lower : ℝ) := by
        norm_num [boundedRandomnessLTightLower, Computation.logInterval,
          Computation.logSeries, Computation.logRadius, Computation.logCenter,
          Finset.sum_range_succ]
      _ ≤ Real.log ((11 : ℝ) / 4) := hlog.1
  · unfold boundedRandomnessL
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 11)]
    calc
      Real.log ((11 : ℝ) / 4) ≤
          ((Computation.logInterval (11 / 4 : ℚ) 30).upper : ℝ) := hlog.2
      _ < boundedRandomnessLTightUpper * 11 := by
        norm_num [boundedRandomnessLTightUpper, Computation.logInterval,
          Computation.logSeries, Computation.logRadius, Computation.logCenter,
          Finset.sum_range_succ]

/-- The first numerical display in Appendix B, interpreted as a certified
absolute-error enclosure of its exact decimal rational. -/
theorem boundedRandomnessStrongGap_decimal_enclosure :
    |boundedRandomnessStrongGap boundedRandomnessL -
        (13496019707 : ℝ) / 1000000000000000000| <
      1 / 1000000000000000000 := by
  let lo : ℝ := boundedRandomnessLTightLower
  let hi : ℝ := boundedRandomnessLTightUpper
  let L : ℝ := boundedRandomnessL
  have hL : L ∈ Set.Ioo lo hi := boundedRandomnessL_tight_mem
  have hlo0 : 0 ≤ lo := by norm_num [lo, boundedRandomnessLTightLower]
  have hL0 : 0 ≤ L := hlo0.trans hL.1.le
  have hp3lo : lo ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hlo0 hL.1.le 3
  have hp3hi : L ^ 3 ≤ hi ^ 3 := pow_le_pow_left₀ hL0 hL.2.le 3
  have hp4lo : lo ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hlo0 hL.1.le 4
  have hp4hi : L ^ 4 ≤ hi ^ 4 := pow_le_pow_left₀ hL0 hL.2.le 4
  have hp5lo : lo ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ hlo0 hL.1.le 5
  have hp5hi : L ^ 5 ≤ hi ^ 5 := pow_le_pow_left₀ hL0 hL.2.le 5
  rw [boundedRandomnessStrongGap_eq]
  rw [abs_lt]
  norm_num [lo, hi, boundedRandomnessLTightLower,
    boundedRandomnessLTightUpper] at hp3lo hp3hi hp4lo hp4hi hp5lo hp5hi ⊢
  constructor <;> nlinarith

/-- The second numerical display in Appendix B, interpreted as a certified
absolute-error enclosure of its exact decimal rational. -/
theorem boundedRandomnessInconsistentGap_decimal_enclosure :
    |boundedRandomnessInconsistentGap boundedRandomnessL -
        (27419103233 : ℝ) / 1000000000000000| <
      1 / 1000000000000000 := by
  let lo : ℝ := boundedRandomnessLTightLower
  let hi : ℝ := boundedRandomnessLTightUpper
  let L : ℝ := boundedRandomnessL
  have hL : L ∈ Set.Ioo lo hi := boundedRandomnessL_tight_mem
  have hlo0 : 0 ≤ lo := by norm_num [lo, boundedRandomnessLTightLower]
  have hL0 : 0 ≤ L := hlo0.trans hL.1.le
  have hp2lo : lo ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlo0 hL.1.le 2
  have hp2hi : L ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ hL0 hL.2.le 2
  have hp3lo : lo ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hlo0 hL.1.le 3
  have hp3hi : L ^ 3 ≤ hi ^ 3 := pow_le_pow_left₀ hL0 hL.2.le 3
  have hp4lo : lo ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hlo0 hL.1.le 4
  have hp4hi : L ^ 4 ≤ hi ^ 4 := pow_le_pow_left₀ hL0 hL.2.le 4
  have hp5lo : lo ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ hlo0 hL.1.le 5
  have hp5hi : L ^ 5 ≤ hi ^ 5 := pow_le_pow_left₀ hL0 hL.2.le 5
  rw [boundedRandomnessInconsistentGap_eq]
  rw [abs_lt]
  norm_num [lo, hi, boundedRandomnessLTightLower,
    boundedRandomnessLTightUpper] at hp2lo hp2hi hp3lo hp3hi hp4lo hp4hi hp5lo hp5hi ⊢
  constructor <;> nlinarith

/-- The denominator in the manuscript's explicit nearest-grid rounding. -/
def manuscriptRoundingDenominator : Nat :=
  ⌈(16 : ℝ) / boundedRandomnessFixedGap⌉₊

/-- The numerator in the manuscript's explicit nearest-grid rounding. -/
def manuscriptRoundingNumerator : Nat :=
  ⌊(manuscriptRoundingDenominator : ℝ) *
      boundedRandomnessMu boundedRandomnessL + 1 / 2⌋₊

/-- The two floor/ceiling formulas displayed in Appendix B. -/
theorem manuscriptRounding_definitions :
    manuscriptRoundingDenominator =
        ⌈(16 : ℝ) / boundedRandomnessFixedGap⌉₊ ∧
      manuscriptRoundingNumerator =
        ⌊(manuscriptRoundingDenominator : ℝ) *
          boundedRandomnessMu boundedRandomnessL + 1 / 2⌋₊ := by
  exact ⟨rfl, rfl⟩

/-- The complete two-step error bound for the explicit nearest-grid rounding
used in Appendix B. -/
theorem manuscriptRounding_error_bound :
    |(manuscriptRoundingNumerator : ℝ) / manuscriptRoundingDenominator -
        boundedRandomnessMu boundedRandomnessL| ≤
        1 / (2 * (manuscriptRoundingDenominator : ℝ)) ∧
      1 / (2 * (manuscriptRoundingDenominator : ℝ)) ≤
        boundedRandomnessFixedGap / 32 := by
  let q : Nat := manuscriptRoundingDenominator
  let r : Nat := manuscriptRoundingNumerator
  let mu : ℝ := boundedRandomnessMu boundedRandomnessL
  let gap : ℝ := boundedRandomnessFixedGap
  have hgap : 0 < gap := by simpa [gap] using boundedRandomnessFixedGap_pos
  have hq : 0 < q := by
    dsimp [q, manuscriptRoundingDenominator]
    exact Nat.ceil_pos.mpr (div_pos (by norm_num) hgap)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hmu0 : 0 < mu := by simpa [mu] using boundedRandomnessMu_pos
  have ha0 : 0 ≤ (q : ℝ) * mu + 1 / 2 := by positivity
  have hfloorLower :
      (r : ℝ) ≤ (q : ℝ) * mu + 1 / 2 := by
    simpa [r, manuscriptRoundingNumerator, q, mu] using
      (Nat.floor_le ha0)
  have hfloorUpper :
      (q : ℝ) * mu + 1 / 2 < (r : ℝ) + 1 := by
    simpa [r, manuscriptRoundingNumerator, q, mu] using
      (Nat.lt_floor_add_one ((q : ℝ) * mu + 1 / 2))
  have hnearest : |(r : ℝ) - (q : ℝ) * mu| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hround : |(r : ℝ) / q - mu| ≤ 1 / (2 * (q : ℝ)) := by
    rw [show (r : ℝ) / q - mu = ((r : ℝ) - q * mu) / q by
      field_simp]
    rw [abs_div, abs_of_pos hqR]
    calc
      |(r : ℝ) - (q : ℝ) * mu| / q ≤ (1 / 2 : ℝ) / q :=
        div_le_div_of_nonneg_right hnearest hqR.le
      _ = 1 / (2 * (q : ℝ)) := by ring
  have hceil : (16 : ℝ) / gap ≤ q := by
    simpa [q, manuscriptRoundingDenominator, gap] using
      (Nat.le_ceil ((16 : ℝ) / gap))
  have hproduct : (16 : ℝ) ≤ (q : ℝ) * gap :=
    (div_le_iff₀ hgap).mp hceil
  have hbudget : 1 / (2 * (q : ℝ)) ≤ gap / 32 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * q)).2
    rw [show gap / 32 * (2 * (q : ℝ)) = gap * q / 16 by ring]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2
    nlinarith
  simpa [q, r, mu, gap] using And.intro hround hbudget

/-- The conservative denominator in the manuscript is indeed larger than a
billion, as asserted after the rounding display. -/
theorem one_billion_lt_manuscriptRoundingDenominator :
    1000000000 < manuscriptRoundingDenominator := by
  let q : Nat := manuscriptRoundingDenominator
  let gap : ℝ := boundedRandomnessFixedGap
  have hgap : 0 < gap := by simpa [gap] using boundedRandomnessFixedGap_pos
  have hq : 0 < q := by
    dsimp [q, manuscriptRoundingDenominator]
    exact Nat.ceil_pos.mpr (div_pos (by norm_num) hgap)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hceil : (16 : ℝ) / gap ≤ q := by
    simpa [q, manuscriptRoundingDenominator, gap] using
      (Nat.le_ceil ((16 : ℝ) / gap))
  have hproduct : (16 : ℝ) ≤ (q : ℝ) * gap :=
    (div_le_iff₀ hgap).mp hceil
  have hstrongUpper :
      boundedRandomnessStrongGap boundedRandomnessL <
        (16 : ℝ) / 1000000000 := by
    have hdec := boundedRandomnessStrongGap_decimal_enclosure
    rw [abs_lt] at hdec
    norm_num at hdec ⊢
    linarith
  have hgapUpper : gap < (16 : ℝ) / 1000000000 := by
    exact (min_le_left _ _).trans_lt hstrongUpper
  have hproductUpper :
      (q : ℝ) * gap < (q : ℝ) * ((16 : ℝ) / 1000000000) :=
    mul_lt_mul_of_pos_left hgapUpper hqR
  have hqLarge : (1000000000 : ℝ) < q := by
    nlinarith
  exact_mod_cast hqLarge

/-- The explicit nearest-grid numerator lies between zero and its denominator,
so the rounded weight is realized by concatenating `r` and `q-r` list copies. -/
theorem manuscriptRoundingNumerator_le_denominator :
    manuscriptRoundingNumerator ≤ manuscriptRoundingDenominator := by
  let q : Nat := manuscriptRoundingDenominator
  let mu : ℝ := boundedRandomnessMu boundedRandomnessL
  have hqLarge : (1000000000 : ℝ) < q := by
    exact_mod_cast one_billion_lt_manuscriptRoundingDenominator
  have hL := boundedRandomnessL_mem
  have hL0 : 0 < boundedRandomnessL := by
    norm_num at hL ⊢
    linarith
  have hLsq : ((101 : ℝ) / 1100) ^ 2 < boundedRandomnessL ^ 2 :=
    pow_lt_pow_left₀ hL.1 (by norm_num) (by norm_num)
  have hcompMu : (1 : ℝ) / 250000 < 1 - mu := by
    dsimp [mu, boundedRandomnessMu]
    norm_num at hLsq ⊢
    nlinarith
  have hscaled : (q : ℝ) / 250000 < (q : ℝ) * (1 - mu) := by
    have hq0 : (0 : ℝ) < q := by positivity
    convert mul_lt_mul_of_pos_left hcompMu hq0 using 1 <;> ring
  have hhalf : (1 : ℝ) / 2 ≤ (q : ℝ) * (1 - mu) := by
    nlinarith
  have haLe : (q : ℝ) * mu + 1 / 2 ≤ q := by
    nlinarith
  dsimp [manuscriptRoundingNumerator]
  exact Nat.floor_le_of_le (by simpa [q, mu] using haLe)

end

end MetricVoting.Upstream


