-- Prove2me | solution 1 for Mpfx.FiniteFormat.hasPositive_of_b_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:03:50.281976+00:00
-- url     : https://prove2.me/submissions/a42ca246-b4d5-409f-8790-0ee08ef9d519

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
import Theorems.hex_06.hex_61.Thm_Mpfx_Format_ofIntZpow_mem
import Theorems.hex_ad.hex_82.Thm_Mpfx_FiniteFormat_unbounded_toFormat
import Theorems.hex_6b.hex_b6.Thm_Mpfx_FiniteFormat_unbounded_p
import Theorems.hex_2e.hex_f2.Thm_Mpfx_FiniteFormat_unbounded_canonicalExp
import Theorems.hex_0b.hex_0d.Thm_Mpfx_FiniteFormat_unbounded_exp
import Theorems.hex_ff.hex_0b.Thm_Mpfx_FiniteFormat_unbounded_b
import Theorems.hex_05.hex_e3.Thm_Mpfx_FiniteFormat_unbounded_unbounded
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
import Theorems.hex_dc.hex_95.Thm_Mpfx_Dyadic_precisionAtMost_neg_iff
import Theorems.hex_10.hex_65.Thm_Mpfx_Dyadic_precisionAtMost_top
import Theorems.hex_a3.hex_6b.Thm_Mpfx_Dyadic_quantumAtLeast_bot
import Theorems.hex_9d.hex_6a.Thm_Mpfx_Dyadic_quantumAtLeast_neg_iff
import Theorems.hex_9a.hex_1a.Thm_Mpfx_coe_real_ofIntZpow_one
import Theorems.hex_fd.hex_e0.Thm_Mpfx_precisionAtMost_one_zpow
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
theorem _root_.solution {F : FiniteFormat} (hb : F.b = ⊤) (n : ℕ) :
    F.toFormat.HasPositive n := by
  set e₀ : ℤ := F.exp.unbotD 0
  refine ⟨fun i => Dyadic.ofIntZpow 1 (e₀ + i), fun i j hij => ?_, fun i => ⟨?_, ?_⟩⟩
  · simp only [coe_real_ofIntZpow_one]
    exact zpow_lt_zpow_right₀ (by norm_num) (by simpa using hij)
  · refine Format.ofIntZpow_mem (precisionAtMost_one_zpow F.pos _) ?_ (by rw [hb]; trivial)
    cases he : F.exp using QExp.recBotCoe with
    | bot => exact bot_le
    | coe e =>
      have : e₀ = e := by simp [e₀, he]
      exact WithBot.coe_le_coe.mpr (by omega)
  · rw [coe_real_ofIntZpow_one]; exact zpow_pos (by norm_num) _
end FiniteFormat
end Mpfx
