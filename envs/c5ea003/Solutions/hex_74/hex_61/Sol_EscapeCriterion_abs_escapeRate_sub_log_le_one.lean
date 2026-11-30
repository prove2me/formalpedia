-- Prove2me | solution 1 for EscapeCriterion.abs_escapeRate_sub_log_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-09-17T23:20:31.475674+00:00
-- url     : https://prove2.me/submissions/fc84d24b-2336-4eb0-b409-953e25d51fda

import Definitions.hex_28.hex_03.Def_Novelty_EscapeCriterionIteration
import Definitions.hex_1d.hex_10.Def_Novelty_EscapeRateGreenFunction
open EscapeCriterion in
theorem solution {c z : ℂ} (hz : escapeRadius c < ‖z‖) :
    |escapeRate c z - Real.log ‖z‖| ≤ 1 := by
  have hR2 : ∀ c : ℂ, 2 ≤ escapeRadius c := fun c => le_max_left _ _
  have hRc : ∀ c : ℂ, ‖c‖ ≤ escapeRadius c := fun c => le_max_right _ _
  have hgrow : ∀ (c w : ℂ), escapeRadius c < ‖w‖ →
      ‖w‖ * (‖w‖ - 1) ≤ ‖MandelbrotEscape.qmap c w‖ := by
    intro c w hw
    have h := norm_sub_le (w ^ 2 + c) c
    simp only [add_sub_cancel_right, norm_pow] at h
    have := hRc c
    unfold MandelbrotEscape.qmap
    nlinarith
  have hgrowth : ∀ (c z : ℂ), escapeRadius c < ‖z‖ → ∀ n, escapeRadius c < ‖orbit c z n‖ ∧
      ‖z‖ ≤ ‖orbit c z n‖ ∧ (‖z‖ - 1) ^ n * ‖z‖ ≤ ‖orbit c z n‖ := by
    intro c z hz n
    induction n with
    | zero => simp [orbit, hz]
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hs : orbit c z (n + 1) = MandelbrotEscape.qmap c (orbit c z n) :=
        Function.iterate_succ_apply' _ _ _
      have hg := hgrow c _ h1
      have hR := hR2 c
      rw [hs]
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      have hz1 : 0 ≤ ‖z‖ - 1 := by linarith
      have hp : 0 ≤ (‖z‖ - 1) ^ n * ‖z‖ := mul_nonneg (pow_nonneg hz1 n) (norm_nonneg z)
      calc (‖z‖ - 1) ^ (n + 1) * ‖z‖ = (‖z‖ - 1) * ((‖z‖ - 1) ^ n * ‖z‖) := by ring
        _ ≤ (‖orbit c z n‖ - 1) * ‖orbit c z n‖ :=
            mul_le_mul (by linarith) h3 hp (by linarith)
        _ = ‖orbit c z n‖ * (‖orbit c z n‖ - 1) := by ring
        _ ≤ _ := hg
  have hstep : ∀ n, |Real.log ‖orbit c z (n + 1)‖ - 2 * Real.log ‖orbit c z n‖| ≤ 2 / ‖orbit c z n‖ := by
    intro n
    have h1 := (hgrowth c z hz n).1
    have hs : orbit c z (n + 1) = MandelbrotEscape.qmap c (orbit c z n) :=
      Function.iterate_succ_apply' _ _ _
    have hcR := hRc c
    have hR := hR2 c
    have hup : ‖orbit c z (n + 1)‖ ≤ ‖orbit c z n‖ ^ 2 + ‖c‖ := by
      rw [hs]
      unfold MandelbrotEscape.qmap
      calc ‖orbit c z n ^ 2 + c‖ ≤ ‖orbit c z n ^ 2‖ + ‖c‖ := norm_add_le _ _
        _ = ‖orbit c z n‖ ^ 2 + ‖c‖ := by rw [norm_pow]
    have hlo : ‖orbit c z n‖ ^ 2 - ‖c‖ ≤ ‖orbit c z (n + 1)‖ := by
      rw [hs]
      unfold MandelbrotEscape.qmap
      have h := norm_sub_le (orbit c z n ^ 2 + c) c
      simp only [add_sub_cancel_right, norm_pow] at h
      linarith
    generalize ‖orbit c z (n + 1)‖ = a at hup hlo ⊢
    generalize ‖orbit c z n‖ = w at h1 hup hlo ⊢
    have hw2 : 2 < w := by linarith
    have hwpos : 0 < w := by linarith
    have hapos : 0 < a := by nlinarith
    have hw2pos : 0 < w ^ 2 := by positivity
    have hlog : Real.log a - 2 * Real.log w = Real.log (a / w ^ 2) := by
      rw [Real.log_div hapos.ne' hw2pos.ne', Real.log_pow]
      push_cast
      ring
    rw [hlog]
    have hxpos : 0 < a / w ^ 2 := div_pos hapos hw2pos
    have hxup : a / w ^ 2 ≤ 1 + 1 / w := by
      rw [div_le_iff₀ hw2pos]
      have : (1 + 1 / w) * w ^ 2 = w ^ 2 + w := by field_simp
      rw [this]
      linarith
    have hxlo : (w - 1) / w ≤ a / w ^ 2 := by
      rw [div_le_div_iff₀ hwpos hw2pos]
      nlinarith
    rw [abs_le]
    constructor
    · have hl := Real.one_sub_inv_le_log_of_pos hxpos
      have hy : (a / w ^ 2)⁻¹ ≤ w / (w - 1) := by
        rw [inv_le_comm₀ hxpos (by apply div_pos hwpos; linarith), inv_div]
        exact hxlo
      have hq : w / (w - 1) ≤ 1 + 2 / w := by
        rw [div_le_iff₀ (by linarith : (0:ℝ) < w - 1)]
        have : (1 + 2 / w) * (w - 1) = w + 1 - 2 / w := by field_simp; ring
        rw [this]
        have : 2 / w ≤ 1 := by rw [div_le_one hwpos]; linarith
        linarith
      have : -(2 / w) ≤ 1 - (a / w ^ 2)⁻¹ := by linarith
      linarith
    · have hl := Real.log_le_sub_one_of_pos hxpos
      have : 1 / w ≤ 2 / w := by
        apply div_le_div_of_nonneg_right (by norm_num) hwpos.le
      linarith
  have hdist : ∀ n : ℕ, dist (logOrbitSeq c z n) (logOrbitSeq c z (n + 1)) ≤ 1 / 2 / 2 ^ n := by
    intro n
    have h := hstep n
    have hw := (hgrowth c z hz n).1
    have hR := hR2 c
    have hwpos : 0 < ‖orbit c z n‖ := by linarith
    have h2w : 2 / ‖orbit c z n‖ ≤ 1 := by
      rw [div_le_one hwpos]
      linarith
    rw [Real.dist_eq]
    unfold logOrbitSeq
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have heq : Real.log ‖orbit c z n‖ / 2 ^ n - Real.log ‖orbit c z (n + 1)‖ / 2 ^ (n + 1)
        = -((Real.log ‖orbit c z (n + 1)‖ - 2 * Real.log ‖orbit c z n‖) / 2 ^ (n + 1)) := by
      rw [pow_succ]
      field_simp
      ring
    rw [heq, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (n + 1))]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (n + 1))]
    have hone : (1 : ℝ) / 2 / 2 ^ n * 2 ^ (n + 1) = 1 := by
      rw [pow_succ]
      have : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp
    rw [hone]
    linarith
  have hcauchy : CauchySeq (logOrbitSeq c z) := cauchySeq_of_le_geometric_two hdist
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim : Filter.Tendsto (logOrbitSeq c z) Filter.atTop (nhds (escapeRate c z)) :=
    tendsto_nhds_limUnder ⟨l, hl⟩
  have hbound : ∀ n : ℕ, dist (logOrbitSeq c z 0) (logOrbitSeq c z n) ≤ 1 := by
    intro n
    have htel : ∀ n : ℕ, dist (logOrbitSeq c z 0) (logOrbitSeq c z n) ≤ 1 - 1 / 2 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc dist (logOrbitSeq c z 0) (logOrbitSeq c z (n + 1))
            ≤ dist (logOrbitSeq c z 0) (logOrbitSeq c z n)
              + dist (logOrbitSeq c z n) (logOrbitSeq c z (n + 1)) := dist_triangle _ _ _
          _ ≤ (1 - 1 / 2 ^ n) + 1 / 2 / 2 ^ n := add_le_add ih (hdist n)
          _ = 1 - 1 / 2 ^ (n + 1) := by
              rw [pow_succ]
              field_simp
              ring
    have hp : (0 : ℝ) < 1 / 2 ^ n := by positivity
    linarith [htel n]
  have hL0 : logOrbitSeq c z 0 = Real.log ‖z‖ := by
    simp [logOrbitSeq, orbit]
  have hclosed : ∀ n : ℕ, logOrbitSeq c z n ∈ Metric.closedBall (logOrbitSeq c z 0) 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_comm]
    exact hbound n
  have hmem := Metric.isClosed_closedBall.mem_of_tendsto hlim (Filter.Eventually.of_forall hclosed)
  rw [Metric.mem_closedBall, Real.dist_eq, hL0] at hmem
  exact hmem
