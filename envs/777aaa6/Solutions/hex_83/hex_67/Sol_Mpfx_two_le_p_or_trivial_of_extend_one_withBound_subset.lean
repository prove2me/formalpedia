-- Prove2me | solution 1 for Mpfx.two_le_p_or_trivial_of_extend_one_withBound_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:00:25.633081+00:00
-- url     : https://prove2.me/submissions/7a680628-798d-4784-b0c4-2adfa4c5abb9

import Definitions.hex_a5.hex_50.Def_Mpfx_Format_Containment
import Definitions.hex_6b.hex_90.Def_Mpfx_Format_Next
import Theorems.hex_c7.hex_d9.Thm_Mpfx_Format_withBound_p
import Theorems.hex_14.hex_71.Thm_Mpfx_Format_withBound_exp
import Theorems.hex_16.hex_ce.Thm_Mpfx_Format_withBound_b
import Theorems.hex_b6.hex_c4.Thm_Mpfx_Format_withBound_specials
import Theorems.hex_79.hex_77.Thm_Mpfx_Format_boundAfterNext_top
import Theorems.hex_09.hex_e3.Thm_Mpfx_FiniteFormat_format_next_eq
import Theorems.hex_8a.hex_7b.Thm_Mpfx_next_mono
import Theorems.hex_38.hex_ab.Thm_Mpfx_Dyadic_coe_abs
import Theorems.hex_65.hex_48.Thm_Mpfx_Dyadic_coe_half
import Theorems.hex_ad.hex_d1.Thm_Mpfx_Dyadic_coe_ofIntZpow
import Theorems.hex_80.hex_d9.Thm_Mpfx_Dyadic_coe_rat_abs
import Theorems.hex_8c.hex_c1.Thm_Mpfx_Dyadic_coe_rat_half
import Theorems.hex_e2.hex_5c.Thm_Mpfx_Dyadic_coe_rat_ofIntZpow
import Theorems.hex_a0.hex_4d.Thm_Mpfx_Dyadic_coe_real_add
import Theorems.hex_bd.hex_f9.Thm_Mpfx_Dyadic_coe_real_inj
import Theorems.hex_71.hex_d5.Thm_Mpfx_Dyadic_coe_real_mul
import Theorems.hex_ac.hex_50.Thm_Mpfx_Dyadic_coe_real_neg
import Theorems.hex_8b.hex_b4.Thm_Mpfx_Dyadic_coe_real_sub
import Theorems.hex_a6.hex_75.Thm_Mpfx_Dyadic_coe_real_zero
import Theorems.hex_42.hex_16.Thm_Mpfx_Dyadic_not_precisionAtMost_one_three_zpow
import Theorems.hex_d6.hex_3e.Thm_Mpfx_Dyadic_precisionAtMost_mono
import Theorems.hex_dc.hex_95.Thm_Mpfx_Dyadic_precisionAtMost_neg_iff
import Theorems.hex_10.hex_65.Thm_Mpfx_Dyadic_precisionAtMost_top
import Theorems.hex_1f.hex_0b.Thm_Mpfx_Dyadic_precisionAtMost_two_three_zpow
import Theorems.hex_a3.hex_6b.Thm_Mpfx_Dyadic_quantumAtLeast_bot
import Theorems.hex_9d.hex_6a.Thm_Mpfx_Dyadic_quantumAtLeast_neg_iff
import Theorems.hex_b4.hex_d3.Thm_Mpfx_Dyadic_quantumAtLeast_ofIntZpow
import Theorems.hex_ca.hex_82.Thm_Mpfx_FiniteFormat_exists_mul_zpow_canonicalExp
import Theorems.hex_9f.hex_72.Thm_Mpfx_FiniteFormat_exp_le_canonicalExp
import Theorems.hex_e8.hex_0a.Thm_Mpfx_FiniteFormat_extend_toFormat
import Theorems.hex_b3.hex_c8.Thm_Mpfx_FiniteFormat_neg_mem
import Theorems.hex_f6.hex_2e.Thm_Mpfx_FiniteFormat_p_pos
import Theorems.hex_ff.hex_0b.Thm_Mpfx_FiniteFormat_unbounded_b
import Theorems.hex_2e.hex_f2.Thm_Mpfx_FiniteFormat_unbounded_canonicalExp
import Theorems.hex_0b.hex_0d.Thm_Mpfx_FiniteFormat_unbounded_exp
import Theorems.hex_6b.hex_b6.Thm_Mpfx_FiniteFormat_unbounded_p
import Theorems.hex_ad.hex_82.Thm_Mpfx_FiniteFormat_unbounded_toFormat
import Theorems.hex_05.hex_e3.Thm_Mpfx_FiniteFormat_unbounded_unbounded
import Theorems.hex_ea.hex_02.Thm_Mpfx_Format_boundOK_neg_iff
import Theorems.hex_9d.hex_ec.Thm_Mpfx_Format_boundOK_zero
import Theorems.hex_ff.hex_e1.Thm_Mpfx_Format_extend_exp_bot
import Theorems.hex_ad.hex_76.Thm_Mpfx_Format_extend_exp_coe
import Theorems.hex_34.hex_df.Thm_Mpfx_Format_finite_mem_values
import Theorems.hex_31.hex_bf.Thm_Mpfx_Format_neg_mem
import Theorems.hex_d1.hex_73.Thm_Mpfx_Format_special_mem_values
import Theorems.hex_e4.hex_28.Thm_Mpfx_Format_two_le_p_of_precision_two_witness
import Theorems.hex_94.hex_0d.Thm_Mpfx_Format_unbounded_b
import Theorems.hex_45.hex_01.Thm_Mpfx_Format_unbounded_exp
import Theorems.hex_48.hex_2a.Thm_Mpfx_Format_unbounded_p
import Theorems.hex_39.hex_a4.Thm_Mpfx_Format_unbounded_specials
import Theorems.hex_a4.hex_bd.Thm_Mpfx_Format_unbounded_unbounded
import Theorems.hex_72.hex_cf.Thm_Mpfx_Special_neg_neg
import Theorems.hex_58.hex_fb.Thm_Mpfx_WithSpecial_neg_finite
import Theorems.hex_c8.hex_bd.Thm_Mpfx_WithSpecial_neg_neg
import Theorems.hex_4e.hex_9a.Thm_Mpfx_WithSpecial_neg_special
import Theorems.hex_2d.hex_a5.Thm_Mpfx_WithSpecial_toReal_finite
import Theorems.hex_c8.hex_90.Thm_Mpfx_WithSpecial_toReal_special
import Theorems.hex_52.hex_45.Thm_Mpfx_abs_coe_real_le_of_boundOK
import Theorems.hex_8f.hex_b1.Thm_Mpfx_boundOK_coe_of_abs_le
import Theorems.hex_9a.hex_1a.Thm_Mpfx_coe_real_ofIntZpow_one
import Theorems.hex_4d.hex_ba.Thm_Mpfx_mem_unbounded_of_mem
attribute [local simp] Mpfx.Dyadic.coe_abs
attribute [local simp] Mpfx.Dyadic.coe_half
attribute [local simp] Mpfx.Dyadic.coe_ofIntZpow
attribute [local simp] Mpfx.Dyadic.coe_rat_abs
attribute [local simp] Mpfx.Dyadic.coe_rat_half
attribute [local simp] Mpfx.Dyadic.coe_rat_ofIntZpow
attribute [local simp] Mpfx.Dyadic.coe_real_add
attribute [local simp] Mpfx.Dyadic.coe_real_inj
attribute [local simp] Mpfx.Dyadic.coe_real_mul
attribute [local simp] Mpfx.Dyadic.coe_real_neg
attribute [local simp] Mpfx.Dyadic.coe_real_sub
attribute [local simp] Mpfx.Dyadic.coe_real_zero
attribute [local simp] Mpfx.Dyadic.precisionAtMost_neg_iff
attribute [local simp] Mpfx.Dyadic.precisionAtMost_top
attribute [local simp] Mpfx.Dyadic.quantumAtLeast_bot
attribute [local simp] Mpfx.Dyadic.quantumAtLeast_neg_iff
attribute [local simp] Mpfx.FiniteFormat.extend_toFormat
attribute [local simp] Mpfx.FiniteFormat.unbounded_b
attribute [local simp] Mpfx.FiniteFormat.unbounded_canonicalExp
attribute [local simp] Mpfx.FiniteFormat.unbounded_exp
attribute [local simp] Mpfx.FiniteFormat.unbounded_p
attribute [local simp] Mpfx.FiniteFormat.unbounded_toFormat
attribute [local simp] Mpfx.FiniteFormat.unbounded_unbounded
attribute [local simp] Mpfx.Format.boundOK_neg_iff
attribute [local simp] Mpfx.Format.boundOK_zero
attribute [local simp] Mpfx.Format.finite_mem_values
attribute [local simp] Mpfx.Format.special_mem_values
attribute [local simp] Mpfx.Format.unbounded_b
attribute [local simp] Mpfx.Format.unbounded_exp
attribute [local simp] Mpfx.Format.unbounded_p
attribute [local simp] Mpfx.Format.unbounded_specials
attribute [local simp] Mpfx.Format.unbounded_unbounded
attribute [local simp] Mpfx.Special.neg_neg
attribute [local simp] Mpfx.WithSpecial.neg_finite
attribute [local simp] Mpfx.WithSpecial.neg_neg
attribute [local simp] Mpfx.WithSpecial.neg_special
attribute [local simp] Mpfx.WithSpecial.toReal_finite
attribute [local simp] Mpfx.WithSpecial.toReal_special


attribute [local simp] Mpfx.Format.withBound_p
attribute [local simp] Mpfx.Format.withBound_exp
attribute [local simp] Mpfx.Format.withBound_b
attribute [local simp] Mpfx.Format.withBound_specials
attribute [local simp] Mpfx.Format.boundAfterNext_top
section
namespace Mpfx
namespace Format
private theorem boundAfterNext_coe {F : Format} {b : NonNegDyadic} (hF : F.b = (b : Bound)) :
    ∃ h, F.boundAfterNext = ((⟨F.next b.val, h⟩ : NonNegDyadic) : Bound) := by
  unfold boundAfterNext; rw [hF]; exact ⟨_, rfl⟩
end Format
namespace FiniteFormat
end FiniteFormat
end Mpfx
end

set_option autoImplicit true
open Mpfx
namespace Mpfx
theorem _root_.solution {F₁ F₂ : FiniteFormat}
    (hsub : ((F₁.extend 1).toFormat.withBound F₁.toFormat.boundAfterNext) ⊆ F₂.toFormat) :
    ((2 : ℕ) : Prec) ≤ F₂.p ∨ ∀ d : _root_.Mpfx.Dyadic, d ∈ F₁ → (d : ℝ) = 0 := by
  by_contra h
  push Not at h
  obtain ⟨h_p_lt, ⟨d₀, hd₀_mem, hd₀_ne⟩⟩ := h
  obtain ⟨d, hd_mem, hd_pos⟩ : ∃ d : _root_.Mpfx.Dyadic, d ∈ F₁ ∧ (0 : ℝ) < d := by
    rcases hd₀_ne.lt_or_gt with h | h
    · exact ⟨-d₀, FiniteFormat.neg_mem hd₀_mem, by rw [_root_.Mpfx.Dyadic.coe_real_neg]; linarith⟩
    · exact ⟨d₀, hd₀_mem, h⟩
  set c := F₁.canonicalExp (d : ℝ)
  -- `d = m · 2^c` with `m ≥ 1`, so `2^c ≤ d`.
  obtain ⟨m, hm⟩ := F₁.exists_mul_zpow_canonicalExp (mem_unbounded_of_mem hd_mem)
  have h2c : (0 : ℝ) < (2 : ℝ) ^ c := zpow_pos two_pos c
  have hd_ge : (2 : ℝ) ^ c ≤ d := by
    have hm0 : (0 : ℝ) < m := pos_of_mul_pos_left (hm ▸ hd_pos) h2c.le
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show (0 : ℤ) < m by exact_mod_cast hm0)
    rw [hm]; nlinarith
  have hp_ext : ((2 : ℕ) : Prec) ≤ (F₁.extend 1).p := by
    change ((2 : ℕ) : Prec) ≤ F₁.p + ((1 : ℕ) : Prec)
    cases hp : F₁.p using ENat.recTopCoe with
    | top => simp
    | coe n => rw [← Nat.cast_add]; exact ENat.coe_le_coe.mpr (Nat.succ_le_succ (F₁.p_pos hp))
  refine absurd (Format.two_le_p_of_precision_two_witness (hsub (_root_.Mpfx.Dyadic.ofIntZpow 3 (c - 1))
    ⟨_root_.Mpfx.Dyadic.precisionAtMost_mono hp_ext (_root_.Mpfx.Dyadic.precisionAtMost_two_three_zpow _),
      _root_.Mpfx.Dyadic.quantumAtLeast_ofIntZpow ?_, ?_⟩)
    (_root_.Mpfx.Dyadic.not_precisionAtMost_one_three_zpow _)) (not_le.mpr h_p_lt)
  · change (F₁.toFormat.extend 1).exp ≤ _
    cases he : F₁.exp using QExp.recBotCoe with
    | bot => rw [Format.extend_exp_bot he]; exact bot_le
    | coe e =>
      rw [Format.extend_exp_coe he]
      exact WithBot.coe_le_coe.mpr (by have := F₁.exp_le_canonicalExp (d : ℝ) he; omega)
  · change Format.boundOK F₁.toFormat.boundAfterNext _
    rcases hF_b : F₁.b with _ | b
    · rw [Format.boundAfterNext_top hF_b]; trivial
    obtain ⟨_, h_bAfter⟩ := Format.boundAfterNext_coe hF_b
    rw [h_bAfter]
    refine boundOK_coe_of_abs_le ?_
    -- `|3 · 2^(c−1)| ≤ 2^c + 2^c ≤ d + 2^c = next d ≤ next b`.
    have hdb : (d : ℝ) ≤ (b.val : ℝ) := by
      have h := hd_mem.2.2
      rw [hF_b] at h
      exact (le_abs_self _).trans (abs_coe_real_le_of_boundOK h)
    have hmono := next_mono (F := F₁) hd_pos.le hdb fun _ => hd_pos
    rw [F₁.format_next_eq hd_pos.le fun _ => hd_pos, _root_.Mpfx.Dyadic.coe_real_add,
      coe_real_ofIntZpow_one] at hmono
    have hc1 : (2 : ℝ) ^ (c - 1) ≤ (2 : ℝ) ^ c := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hv : ((_root_.Mpfx.Dyadic.ofIntZpow 3 (c - 1) : _root_.Mpfx.Dyadic) : ℝ) = (2 : ℝ) ^ c + (2 : ℝ) ^ (c - 1) := by
      rw [_root_.Mpfx.Dyadic.coe_ofIntZpow, zpow_sub_one₀ two_ne_zero]; push_cast; ring
    rw [hv, abs_of_pos (by positivity)]
    linarith
end Mpfx
