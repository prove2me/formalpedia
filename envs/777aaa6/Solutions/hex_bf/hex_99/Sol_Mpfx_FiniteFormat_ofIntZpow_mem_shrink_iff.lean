-- Prove2me | solution 1 for Mpfx.FiniteFormat.ofIntZpow_mem_shrink_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:09:47.891183+00:00
-- url     : https://prove2.me/submissions/5dd510a9-5da5-4908-a89f-59f446ab69c8

import Definitions.hex_6b.hex_90.Def_Mpfx_Format_Next
import Definitions.hex_17.hex_e0.Def_Mpfx_Format_CanonicalExp
import Definitions.hex_3c.hex_25.Def_Mpfx_Format_Parity
import Theorems.hex_ee.hex_dc.Thm_Mpfx_FiniteFormat_IsOdd_neg_iff
import Theorems.hex_2e.hex_62.Thm_Mpfx_FiniteFormat_isEven_zero
import Theorems.hex_f2.hex_18.Thm_Mpfx_FiniteFormat_IsEven_neg_iff
import Theorems.hex_38.hex_ab.Thm_Mpfx_Dyadic_coe_abs
import Theorems.hex_65.hex_48.Thm_Mpfx_Dyadic_coe_half
import Theorems.hex_ad.hex_d1.Thm_Mpfx_Dyadic_coe_ofIntZpow
import Theorems.hex_8c.hex_9c.Thm_Mpfx_Dyadic_coe_ofIntZpow_ne_zero
import Theorems.hex_80.hex_d9.Thm_Mpfx_Dyadic_coe_rat_abs
import Theorems.hex_8c.hex_c1.Thm_Mpfx_Dyadic_coe_rat_half
import Theorems.hex_e2.hex_5c.Thm_Mpfx_Dyadic_coe_rat_ofIntZpow
import Theorems.hex_a0.hex_4d.Thm_Mpfx_Dyadic_coe_real_add
import Theorems.hex_bd.hex_f9.Thm_Mpfx_Dyadic_coe_real_inj
import Theorems.hex_71.hex_d5.Thm_Mpfx_Dyadic_coe_real_mul
import Theorems.hex_ac.hex_50.Thm_Mpfx_Dyadic_coe_real_neg
import Theorems.hex_8b.hex_b4.Thm_Mpfx_Dyadic_coe_real_sub
import Theorems.hex_a6.hex_75.Thm_Mpfx_Dyadic_coe_real_zero
import Theorems.hex_9a.hex_94.Thm_Mpfx_Dyadic_ext_real
import Theorems.hex_dc.hex_95.Thm_Mpfx_Dyadic_precisionAtMost_neg_iff
import Theorems.hex_10.hex_65.Thm_Mpfx_Dyadic_precisionAtMost_top
import Theorems.hex_a3.hex_6b.Thm_Mpfx_Dyadic_quantumAtLeast_bot
import Theorems.hex_9d.hex_6a.Thm_Mpfx_Dyadic_quantumAtLeast_neg_iff
import Theorems.hex_67.hex_01.Thm_Mpfx_FiniteFormat_canonicalExp_shrink
import Theorems.hex_ca.hex_82.Thm_Mpfx_FiniteFormat_exists_mul_zpow_canonicalExp
import Theorems.hex_e8.hex_0a.Thm_Mpfx_FiniteFormat_extend_toFormat
import Theorems.hex_f6.hex_2e.Thm_Mpfx_FiniteFormat_p_pos
import Theorems.hex_90.hex_2f.Thm_Mpfx_FiniteFormat_shrink_exp_bot
import Theorems.hex_6c.hex_5e.Thm_Mpfx_FiniteFormat_shrink_exp_coe
import Theorems.hex_ff.hex_0b.Thm_Mpfx_FiniteFormat_unbounded_b
import Theorems.hex_2e.hex_f2.Thm_Mpfx_FiniteFormat_unbounded_canonicalExp
import Theorems.hex_0b.hex_0d.Thm_Mpfx_FiniteFormat_unbounded_exp
import Theorems.hex_6b.hex_b6.Thm_Mpfx_FiniteFormat_unbounded_p
import Theorems.hex_ad.hex_82.Thm_Mpfx_FiniteFormat_unbounded_toFormat
import Theorems.hex_05.hex_e3.Thm_Mpfx_FiniteFormat_unbounded_unbounded
import Theorems.hex_79.hex_77.Thm_Mpfx_Format_boundAfterNext_top
import Theorems.hex_ea.hex_02.Thm_Mpfx_Format_boundOK_neg_iff
import Theorems.hex_9d.hex_ec.Thm_Mpfx_Format_boundOK_zero
import Theorems.hex_34.hex_df.Thm_Mpfx_Format_finite_mem_values
import Theorems.hex_d1.hex_73.Thm_Mpfx_Format_special_mem_values
import Theorems.hex_94.hex_0d.Thm_Mpfx_Format_unbounded_b
import Theorems.hex_45.hex_01.Thm_Mpfx_Format_unbounded_exp
import Theorems.hex_48.hex_2a.Thm_Mpfx_Format_unbounded_p
import Theorems.hex_39.hex_a4.Thm_Mpfx_Format_unbounded_specials
import Theorems.hex_a4.hex_bd.Thm_Mpfx_Format_unbounded_unbounded
import Theorems.hex_16.hex_ce.Thm_Mpfx_Format_withBound_b
import Theorems.hex_14.hex_71.Thm_Mpfx_Format_withBound_exp
import Theorems.hex_c7.hex_d9.Thm_Mpfx_Format_withBound_p
import Theorems.hex_b6.hex_c4.Thm_Mpfx_Format_withBound_specials
import Theorems.hex_72.hex_cf.Thm_Mpfx_Special_neg_neg
import Theorems.hex_58.hex_fb.Thm_Mpfx_WithSpecial_neg_finite
import Theorems.hex_c8.hex_bd.Thm_Mpfx_WithSpecial_neg_neg
import Theorems.hex_4e.hex_9a.Thm_Mpfx_WithSpecial_neg_special
import Theorems.hex_2d.hex_a5.Thm_Mpfx_WithSpecial_toReal_finite
import Theorems.hex_c8.hex_90.Thm_Mpfx_WithSpecial_toReal_special
import Theorems.hex_4b.hex_90.Thm_Mpfx_coeff_eq_of_shift
import Theorems.hex_5c.hex_b7.Thm_Mpfx_ofIntZpow_mem_unbounded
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
attribute [local simp] Mpfx.Format.boundAfterNext_top
attribute [local simp] Mpfx.Format.boundOK_neg_iff
attribute [local simp] Mpfx.Format.boundOK_zero
attribute [local simp] Mpfx.Format.finite_mem_values
attribute [local simp] Mpfx.Format.special_mem_values
attribute [local simp] Mpfx.Format.unbounded_b
attribute [local simp] Mpfx.Format.unbounded_exp
attribute [local simp] Mpfx.Format.unbounded_p
attribute [local simp] Mpfx.Format.unbounded_specials
attribute [local simp] Mpfx.Format.unbounded_unbounded
attribute [local simp] Mpfx.Format.withBound_b
attribute [local simp] Mpfx.Format.withBound_exp
attribute [local simp] Mpfx.Format.withBound_p
attribute [local simp] Mpfx.Format.withBound_specials
attribute [local simp] Mpfx.Special.neg_neg
attribute [local simp] Mpfx.WithSpecial.neg_finite
attribute [local simp] Mpfx.WithSpecial.neg_neg
attribute [local simp] Mpfx.WithSpecial.neg_special
attribute [local simp] Mpfx.WithSpecial.toReal_finite
attribute [local simp] Mpfx.WithSpecial.toReal_special


attribute [local simp] Mpfx.FiniteFormat.IsOdd.neg_iff
attribute [local simp] Mpfx.FiniteFormat.isEven_zero
attribute [local simp] Mpfx.FiniteFormat.IsEven.neg_iff

set_option autoImplicit true
open Mpfx
open Mpfx.FiniteFormat
namespace Mpfx.FiniteFormat
theorem _root_.solution (F : FiniteFormat) (h : F.p ≠ ((1 : ℕ) : Prec))
    {k e : ℤ} (he : F.exp ≤ (e : QExp)) (hk : ∀ p : ℕ, F.p = p → |k| ≤ 2 ^ p)
    (hce : k ≠ 0 → e ≤ F.canonicalExp (Dyadic.ofIntZpow k e)) :
    Dyadic.ofIntZpow k e ∈ (F.shrink h).unbounded ↔ Even k := by
  constructor
  · intro hmem
    by_contra hodd
    have hk0 : k ≠ 0 := by rintro rfl; exact hodd Even.zero
    have hkc := hce hk0
    obtain ⟨m, hm⟩ := (F.shrink h).exists_mul_zpow_canonicalExp hmem
    rw [canonicalExp_shrink F h (Dyadic.coe_ofIntZpow_ne_zero hk0 e)] at hm
    -- `k · 2^e = m · 2^(c + 1)` with `e < c + 1` makes `k` even.
    have hshift := coeff_eq_of_shift (K := ℝ) (by omega) ((Dyadic.coe_ofIntZpow k e).symm.trans hm)
    exact hodd (hshift ▸ (Int.even_pow.mpr ⟨even_two, by omega⟩).mul_left m)
  · rintro ⟨j, rfl⟩
    have hd : Dyadic.ofIntZpow (j + j) e = Dyadic.ofIntZpow j (e + 1) := Dyadic.ext_real (by
      simp only [Dyadic.coe_ofIntZpow]; rw [zpow_add_one₀ two_ne_zero]; push_cast; ring)
    rw [hd]
    refine ofIntZpow_mem_unbounded _ (fun {e'} he' => ?_) (fun {p} hp => ?_)
    · cases hexp : F.exp using QExp.recBotCoe with
      | bot => rw [shrink_exp_bot h hexp] at he'; exact absurd he' WithBot.bot_ne_coe
      | coe e₀ =>
        rw [shrink_exp_coe h hexp] at he'
        rw [hexp] at he
        have h1 := WithBot.coe_inj.mp he'
        have h2 := WithBot.coe_le_coe.mp he
        omega
    · change F.p - 1 = _ at hp
      cases hF : F.p using ENat.recTopCoe with
      | top => rw [hF] at hp; exact absurd hp (ENat.top_ne_coe p)
      | coe n =>
        rw [hF] at hp
        have h1 : n ≠ 1 := fun h1 => h (by rw [hF, h1])
        have hn : n = p + 1 := by
          have : n - 1 = p := ENat.coe_inj.mp hp
          have := F.p_pos hF
          omega
        have := hk n hF
        rw [hn, pow_succ, ← two_mul, abs_mul, abs_two] at this
        linarith
end Mpfx.FiniteFormat
