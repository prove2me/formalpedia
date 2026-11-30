-- Prove2me | solution 1 for Mpfx.FiniteFormat.exists_mul_zpow_canonicalExp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T05:52:00.860749+00:00
-- url     : https://prove2.me/submissions/c9bd3a17-3d53-4fe3-b545-d9582c8b04b5

import Definitions.hex_f7.hex_7a.Def_Mpfx_Dyadic
import Mathlib.Data.Int.Log
import Definitions.hex_fe.hex_e7.Def_Mpfx_Format_Defs
import Theorems.hex_72.hex_cf.Thm_Mpfx_Special_neg_neg
import Theorems.hex_58.hex_fb.Thm_Mpfx_WithSpecial_neg_finite
import Theorems.hex_4e.hex_9a.Thm_Mpfx_WithSpecial_neg_special
import Theorems.hex_c8.hex_bd.Thm_Mpfx_WithSpecial_neg_neg
import Theorems.hex_2d.hex_a5.Thm_Mpfx_WithSpecial_toReal_finite
import Theorems.hex_c8.hex_90.Thm_Mpfx_WithSpecial_toReal_special
import Theorems.hex_48.hex_2a.Thm_Mpfx_Format_unbounded_p
import Theorems.hex_45.hex_01.Thm_Mpfx_Format_unbounded_exp
import Theorems.hex_94.hex_0d.Thm_Mpfx_Format_unbounded_b
import Theorems.hex_39.hex_a4.Thm_Mpfx_Format_unbounded_specials
import Theorems.hex_a4.hex_bd.Thm_Mpfx_Format_unbounded_unbounded
import Theorems.hex_34.hex_df.Thm_Mpfx_Format_finite_mem_values
import Theorems.hex_d1.hex_73.Thm_Mpfx_Format_special_mem_values
import Theorems.hex_9d.hex_ec.Thm_Mpfx_Format_boundOK_zero
import Theorems.hex_ea.hex_02.Thm_Mpfx_Format_boundOK_neg_iff
import Theorems.hex_ad.hex_82.Thm_Mpfx_FiniteFormat_unbounded_toFormat
import Theorems.hex_6b.hex_b6.Thm_Mpfx_FiniteFormat_unbounded_p
import Theorems.hex_2e.hex_f2.Thm_Mpfx_FiniteFormat_unbounded_canonicalExp
import Theorems.hex_0b.hex_0d.Thm_Mpfx_FiniteFormat_unbounded_exp
import Theorems.hex_ff.hex_0b.Thm_Mpfx_FiniteFormat_unbounded_b
import Theorems.hex_05.hex_e3.Thm_Mpfx_FiniteFormat_unbounded_unbounded
import Theorems.hex_47.hex_b3.Thm_Mpfx_canonicalExp_expBot
import Theorems.hex_7e.hex_ff.Thm_Mpfx_canonicalExp_expFinite
import Theorems.hex_6a.hex_08.Thm_Mpfx_canonicalExp_pTop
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
import Theorems.hex_b6.hex_47.Thm_Mpfx_Dyadic_precisionAtMost_coe_real
import Theorems.hex_dc.hex_95.Thm_Mpfx_Dyadic_precisionAtMost_neg_iff
import Theorems.hex_10.hex_65.Thm_Mpfx_Dyadic_precisionAtMost_top
import Theorems.hex_a3.hex_6b.Thm_Mpfx_Dyadic_quantumAtLeast_bot
import Theorems.hex_f1.hex_74.Thm_Mpfx_Dyadic_quantumAtLeast_coe_real
import Theorems.hex_9d.hex_6a.Thm_Mpfx_Dyadic_quantumAtLeast_neg_iff
import Theorems.hex_82.hex_d1.Thm_Mpfx_abs_mul_two_zpow
import Theorems.hex_b8.hex_40.Thm_Mpfx_two_zpow_shift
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


attribute [local simp] Mpfx.Special.neg_neg
attribute [local simp] Mpfx.WithSpecial.neg_finite
attribute [local simp] Mpfx.WithSpecial.neg_special
attribute [local simp] Mpfx.WithSpecial.neg_neg
attribute [local simp] Mpfx.WithSpecial.toReal_finite
attribute [local simp] Mpfx.WithSpecial.toReal_special
attribute [local simp] Mpfx.Format.unbounded_p
attribute [local simp] Mpfx.Format.unbounded_exp
attribute [local simp] Mpfx.Format.unbounded_b
attribute [local simp] Mpfx.Format.unbounded_specials
attribute [local simp] Mpfx.Format.unbounded_unbounded
attribute [local simp] Mpfx.Format.finite_mem_values
attribute [local simp] Mpfx.Format.special_mem_values
attribute [local simp] Mpfx.Format.boundOK_zero
attribute [local simp] Mpfx.Format.boundOK_neg_iff
attribute [local simp] Mpfx.FiniteFormat.unbounded_toFormat
attribute [local simp] Mpfx.FiniteFormat.unbounded_p
attribute [local simp] Mpfx.FiniteFormat.unbounded_canonicalExp
attribute [local simp] Mpfx.FiniteFormat.unbounded_exp
attribute [local simp] Mpfx.FiniteFormat.unbounded_b
attribute [local simp] Mpfx.FiniteFormat.unbounded_unbounded

set_option autoImplicit true
open Mpfx
namespace Mpfx
namespace FiniteFormat
theorem _root_.solution (F : FiniteFormat) {z : Dyadic}
    (hz : z ∈ F.unbounded) : ∃ m : ℤ, (z : ℝ) = m * (2 : ℝ) ^ F.canonicalExp z := by
  by_cases hz0 : (z : ℝ) = 0
  · exact ⟨0, by simp [hz0]⟩
  have hquant : ∀ e : ℤ, F.exp = e → ∃ m : ℤ, (z : ℝ) = m * (2 : ℝ) ^ e := fun e he =>
    (Dyadic.quantumAtLeast_coe_real e z).mp (he ▸ hz.2.1)
  have hprec : ∀ p : ℕ, F.p = p →
      ∃ m : ℤ, (z : ℝ) = m * (2 : ℝ) ^ (Int.log 2 |(z : ℝ)| + 1 - p) := fun p hp => by
    obtain ⟨c, e, hce, hc⟩ := (Dyadic.precisionAtMost_coe_real p z).mp (hp ▸ hz.1)
    -- `2^⌊log₂|z|⌋ ≤ |z| = |c|·2^e < 2^(p+e)`, so the precision term is at most `e`.
    have hlo : (2 : ℝ) ^ Int.log 2 |(z : ℝ)| ≤ |(z : ℝ)| := by
      have := Int.zpow_log_le_self (b := 2) (by norm_num) (abs_pos.mpr hz0)
      exact_mod_cast this
    have hhi : |(z : ℝ)| < (2 : ℝ) ^ ((p : ℤ) + e) := by
      rw [hce, abs_mul_two_zpow, zpow_add₀ two_ne_zero, zpow_natCast]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hc) (zpow_pos two_pos e)
    have hle : Int.log 2 |(z : ℝ)| + 1 - p ≤ e := by
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hlo.trans_lt hhi)
      omega
    exact ⟨_, hce.trans (two_zpow_shift c hle)⟩
  cases hp : F.p using ENat.recTopCoe with
  | top =>
    cases he : F.exp using QExp.recBotCoe with
    | bot => exact (F.finite.elim (· hp) (· he)).elim
    | coe e => rw [canonicalExp_pTop hp he]; exact hquant e he
  | coe p =>
    cases he : F.exp using QExp.recBotCoe with
    | bot => rw [canonicalExp_expBot hp he hz0]; exact hprec p hp
    | coe e =>
      rw [canonicalExp_expFinite hp he hz0]
      rcases le_total (Int.log 2 |(z : ℝ)| + 1 - p) e with h | h
      · rw [max_eq_right h]; exact hquant e he
      · rw [max_eq_left h]; exact hprec p hp
end FiniteFormat
end Mpfx
