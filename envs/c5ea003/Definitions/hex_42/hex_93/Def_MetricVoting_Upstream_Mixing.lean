-- Prove2me | Definitions.hex_42.hex_93.Def_MetricVoting_Upstream_Mixing
-- name    : MetricVoting_Upstream_Mixing
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:55:32.08976+00:00
-- url     : https://prove2.me/theorems/4293c5a0-a34c-57e1-a4d2-5308ea212931
-- title:
--   Exact algebra for the strongly-consistent/inconsistent mixture
-- statement:
--   This module isolates Appendix B of Cai et al. and the rational-rounding
--   calculation in `aaai.tex`, `app:br-consequence`.  The two component distortion
--   bounds remain the mathematical outputs to be supplied by the Maximal/Stable
--   lottery analysis; all mixing and numerical loss calculations are proved here.

import Definitions.hex_ba.hex_a7.Def_MetricVoting_Numerics
import Definitions.hex_4d.hex_39.Def_MetricVoting_Upstream_ListMixing

/-!
# Exact algebra for the strongly-consistent/inconsistent mixture

This module isolates Appendix B of Cai et al. and the rational-rounding
calculation in `aaai.tex`, `app:br-consequence`.  The two component distortion
bounds remain the mathematical outputs to be supplied by the Maximal/Stable
lottery analysis; all mixing and numerical loss calculations are proved here.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

noncomputable section

/-- Linear interpolation of two distortion bounds. -/
def mixBound (p x y : Real) : Real := p * x + (1 - p) * y

/-- Maximal-lottery bound in the strongly-consistent branch. -/
def strongMaximalBound : Real :=
  3 + boundedRandomnessA boundedRandomnessL

/-- Pruned-lottery bound in the strongly-consistent branch. -/
def strongPrunedBound : Real :=
  3 - boundedRandomnessC boundedRandomnessL

/-- Maximal-lottery bound in the non-strongly-consistent branch. -/
def inconsistentMaximalBound : Real :=
  3 + boundedRandomnessA boundedRandomnessL -
    boundedRandomnessB boundedRandomnessL

/-- The uniform constant used for the pruned component in the inconsistent
branch (Claim B.2 in the cited source). -/
def inconsistentPrunedBound : Real := 15

/-- Exact identity behind Claim B.4. -/
theorem strong_mix_at_mu :
    mixBound (boundedRandomnessMu boundedRandomnessL)
        strongMaximalBound strongPrunedBound =
      3 - boundedRandomnessStrongGap boundedRandomnessL := by
  unfold mixBound strongMaximalBound strongPrunedBound
    boundedRandomnessStrongGap
  ring

/-- Exact identity behind Claim B.5. -/
theorem inconsistent_mix_at_mu :
    mixBound (boundedRandomnessMu boundedRandomnessL)
        inconsistentMaximalBound inconsistentPrunedBound =
      3 - boundedRandomnessInconsistentGap boundedRandomnessL := by
  unfold mixBound inconsistentMaximalBound inconsistentPrunedBound
    boundedRandomnessInconsistentGap
  ring

theorem boundedRandomnessFixedGap_pos :
    0 < boundedRandomnessFixedGap := by
  have h := explicitDistortionGap
  nlinarith

theorem boundedRandomnessFixedGap_le_strong :
    boundedRandomnessFixedGap ≤
      boundedRandomnessStrongGap boundedRandomnessL := by
  exact min_le_left _ _

theorem boundedRandomnessFixedGap_le_inconsistent :
    boundedRandomnessFixedGap ≤
      boundedRandomnessInconsistentGap boundedRandomnessL := by
  exact min_le_right _ _

/-- Both metric regimes have gap at least `boundedRandomnessFixedGap` before
rationally rounding the mixing probability. -/
theorem fixed_gap_before_rounding :
    mixBound (boundedRandomnessMu boundedRandomnessL)
          strongMaximalBound strongPrunedBound ≤
        3 - boundedRandomnessFixedGap ∧
      mixBound (boundedRandomnessMu boundedRandomnessL)
          inconsistentMaximalBound inconsistentPrunedBound ≤
        3 - boundedRandomnessFixedGap := by
  constructor
  · rw [strong_mix_at_mu]
    linarith [boundedRandomnessFixedGap_le_strong]
  · rw [inconsistent_mix_at_mu]
    linarith [boundedRandomnessFixedGap_le_inconsistent]

/-- The absolute slope of the strong-case interpolation is at most `16`. -/
theorem strong_slope_abs_le :
    |strongMaximalBound - strongPrunedBound| ≤ 16 := by
  have hL := boundedRandomnessL_mem
  unfold strongMaximalBound strongPrunedBound boundedRandomnessA
    boundedRandomnessC
  rw [abs_of_nonneg]
  · norm_num at hL ⊢
    nlinarith [sq_nonneg (boundedRandomnessL - 23 / 250)]
  · norm_num at hL ⊢
    have hL0 : 0 ≤ boundedRandomnessL := by linarith
    have hhalf : boundedRandomnessL ≤ 1 / 2 := by linarith
    have hprod : 0 ≤ boundedRandomnessL * (1 / 2 - boundedRandomnessL) :=
      mul_nonneg hL0 (sub_nonneg.mpr hhalf)
    nlinarith [sq_nonneg boundedRandomnessL]

/-- The absolute slope of the inconsistent-case interpolation is at most
`16`. -/
theorem inconsistent_slope_abs_le :
    |inconsistentMaximalBound - inconsistentPrunedBound| ≤ 16 := by
  have hL := boundedRandomnessL_mem
  unfold inconsistentMaximalBound inconsistentPrunedBound
    boundedRandomnessA boundedRandomnessB
  rw [abs_of_nonpos]
  · norm_num at hL ⊢
    nlinarith [sq_nonneg (boundedRandomnessL - 23 / 250)]
  · norm_num at hL ⊢
    nlinarith [sq_nonneg boundedRandomnessL]

/-- Changing the mixing probability is Lipschitz with the difference of the
two component bounds as coefficient. -/
theorem mixBound_sub_mixBound (p q x y : Real) :
    mixBound p x y - mixBound q x y = (p - q) * (x - y) := by
  unfold mixBound
  ring

theorem mixBound_perturbation_le (p q x y delta S : Real)
    (hdelta : |p - q| ≤ delta) (hslope : |x - y| ≤ S)
    (hdelta0 : 0 ≤ delta) (hS0 : 0 ≤ S) :
    mixBound p x y ≤ mixBound q x y + delta * S := by
  have habs : |mixBound p x y - mixBound q x y| ≤ delta * S := by
    rw [mixBound_sub_mixBound, abs_mul]
    exact mul_le_mul hdelta hslope (abs_nonneg _) hdelta0
  linarith [le_abs_self (mixBound p x y - mixBound q x y)]

/-- The manuscript's rational-rounding budget: an error of at most
`gap/32` in the mixing weight consumes at most half the certified gap. -/
theorem fixed_gap_after_rounding (p : Real)
    (hp : |p - boundedRandomnessMu boundedRandomnessL| ≤
      boundedRandomnessFixedGap / 32) :
    mixBound p strongMaximalBound strongPrunedBound ≤
          3 - boundedRandomnessFixedGap / 2 ∧
      mixBound p inconsistentMaximalBound inconsistentPrunedBound ≤
          3 - boundedRandomnessFixedGap / 2 := by
  have hgap0 : 0 ≤ boundedRandomnessFixedGap / 32 := by
    exact div_nonneg (le_of_lt boundedRandomnessFixedGap_pos) (by norm_num)
  have hpre := fixed_gap_before_rounding
  constructor
  · have hpert := mixBound_perturbation_le p
      (boundedRandomnessMu boundedRandomnessL)
      strongMaximalBound strongPrunedBound
      (boundedRandomnessFixedGap / 32) 16 hp strong_slope_abs_le hgap0 (by norm_num)
    nlinarith
  · have hpert := mixBound_perturbation_le p
      (boundedRandomnessMu boundedRandomnessL)
      inconsistentMaximalBound inconsistentPrunedBound
      (boundedRandomnessFixedGap / 32) 16 hp inconsistent_slope_abs_le hgap0 (by norm_num)
    nlinarith

/-- The post-rounding gap is an admissible positive bounded-randomness
improvement. -/
theorem roundedGap_mem :
    boundedRandomnessFixedGap / 2 ∈ Set.Ioc (0 : Real) 2 := by
  constructor
  · exact div_pos boundedRandomnessFixedGap_pos (by norm_num)
  · have hmin := boundedRandomnessFixedGap_le_strong
    have hL := boundedRandomnessL_mem
    have hL0 : 0 ≤ boundedRandomnessL := by
      norm_num at hL ⊢
      linarith
    have hL1 : boundedRandomnessL ≤ 1 := by
      norm_num at hL ⊢
      linarith
    have hLhalf : boundedRandomnessL ≤ 1 / 2 := by
      norm_num at hL ⊢
      linarith
    have hLsq : boundedRandomnessL ^ 2 ≤ 1 :=
      by simpa using pow_le_pow_left₀ hL0 hL1 2
    have hmu0 : 0 ≤ boundedRandomnessMu boundedRandomnessL := by
      unfold boundedRandomnessMu
      nlinarith
    have homu0 : 0 ≤ 1 - boundedRandomnessMu boundedRandomnessL := by
      unfold boundedRandomnessMu
      nlinarith [sq_nonneg boundedRandomnessL]
    have homu1 : 1 - boundedRandomnessMu boundedRandomnessL ≤ 1 := by
      unfold boundedRandomnessMu
      nlinarith
    have hC0 : 0 ≤ boundedRandomnessC boundedRandomnessL := by
      unfold boundedRandomnessC
      have hp : 0 ≤ boundedRandomnessL * (1 / 2 - boundedRandomnessL) :=
        mul_nonneg hL0 (sub_nonneg.mpr hLhalf)
      nlinarith
    have hC1 : boundedRandomnessC boundedRandomnessL ≤ 1 := by
      unfold boundedRandomnessC
      nlinarith [sq_nonneg boundedRandomnessL]
    have hA0 : 0 ≤ boundedRandomnessA boundedRandomnessL := by
      unfold boundedRandomnessA
      positivity
    have hprod :
        (1 - boundedRandomnessMu boundedRandomnessL) *
            boundedRandomnessC boundedRandomnessL ≤ 1 :=
      mul_le_one₀ homu1 hC0 hC1
    unfold boundedRandomnessStrongGap at hmin
    have hstrong :
        boundedRandomnessStrongGap boundedRandomnessL ≤ 1 := by
      unfold boundedRandomnessStrongGap
      nlinarith [mul_nonneg hmu0 hA0]
    nlinarith

end

end MetricVoting.Upstream


