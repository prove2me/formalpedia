-- Prove2me | solution 1 for Fpy.DigitBound.Term.eval_decode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:44:37.238637+00:00
-- url     : https://prove2.me/submissions/250caf64-5de3-410e-930b-d375d9fbb966

import Definitions.hex_14.hex_6b.Def_Fpy_DigitBound_Sound
import Definitions.hex_24.hex_b6.Def_Fpy_DigitBound_Encode
import Theorems.hex_d6.hex_44.Thm_Fpy_DigitBound_EInt_add_top
import Theorems.hex_9d.hex_0c.Thm_Fpy_DigitBound_EInt_top_add
import Theorems.hex_6e.hex_a0.Thm_Fpy_DigitBound_EInt_top_add_coe
import Theorems.hex_a9.hex_75.Thm_Fpy_DigitBound_coe_add_coe
import Theorems.hex_22.hex_b7.Thm_Fpy_DigitBound_lsbOf_abs
import Theorems.hex_92.hex_6c.Thm_Fpy_DigitBound_lsbOf_neg
import Theorems.hex_fe.hex_c8.Thm_Fpy_DigitBound_msbOf_abs
import Theorems.hex_2c.hex_2e.Thm_Fpy_DigitBound_msbOf_neg
import Theorems.hex_91.hex_2d.Thm_Fpy_DigitBound_numOfE_bot
import Theorems.hex_53.hex_64.Thm_Fpy_DigitBound_numOfE_coe
import Theorems.hex_68.hex_aa.Thm_Fpy_DigitBound_numOfE_top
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
import Theorems.hex_6c.hex_6c.Thm_Mpfx_FiniteFormat_IsEven_neg
import Theorems.hex_f2.hex_18.Thm_Mpfx_FiniteFormat_IsEven_neg_iff
import Theorems.hex_e6.hex_9e.Thm_Mpfx_FiniteFormat_IsOdd_neg
import Theorems.hex_ee.hex_dc.Thm_Mpfx_FiniteFormat_IsOdd_neg_iff
import Theorems.hex_e8.hex_0a.Thm_Mpfx_FiniteFormat_extend_toFormat
import Theorems.hex_2e.hex_62.Thm_Mpfx_FiniteFormat_isEven_zero
import Theorems.hex_ff.hex_0b.Thm_Mpfx_FiniteFormat_unbounded_b
import Theorems.hex_2e.hex_f2.Thm_Mpfx_FiniteFormat_unbounded_canonicalExp
import Theorems.hex_0b.hex_0d.Thm_Mpfx_FiniteFormat_unbounded_exp
import Theorems.hex_10.hex_2d.Thm_Mpfx_FiniteFormat_unbounded_isUndefined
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
import Theorems.hex_b1.hex_dc.Thm_Mpfx_rnd_special
attribute [local simp] Fpy.DigitBound.EInt.top_add_coe
attribute [local simp] Fpy.DigitBound.lsbOf_abs
attribute [local simp] Fpy.DigitBound.lsbOf_neg
attribute [local simp] Fpy.DigitBound.msbOf_abs
attribute [local simp] Fpy.DigitBound.msbOf_neg
attribute [local simp] Fpy.DigitBound.numOfE_bot
attribute [local simp] Fpy.DigitBound.numOfE_coe
attribute [local simp] Fpy.DigitBound.numOfE_top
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
attribute [local simp] Mpfx.FiniteFormat.IsEven.neg_iff
attribute [local simp] Mpfx.FiniteFormat.IsOdd.neg_iff
attribute [local simp] Mpfx.FiniteFormat.extend_toFormat
attribute [local simp] Mpfx.FiniteFormat.isEven_zero
attribute [local simp] Mpfx.FiniteFormat.unbounded_b
attribute [local simp] Mpfx.FiniteFormat.unbounded_canonicalExp
attribute [local simp] Mpfx.FiniteFormat.unbounded_exp
attribute [local simp] Mpfx.FiniteFormat.unbounded_isUndefined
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
attribute [local simp] Mpfx.rnd_special



set_option autoImplicit true
open Fpy Fpy.DigitBound
open Mpfx
namespace Fpy.DigitBound
namespace Term
theorem _root_.solution (M : IModel) : ∀ t : Term,
    ¬(t.enc.top.holds M ∧ t.enc.bot.holds M) ∧
      t.eval M.decode = decodeE (t.enc.top.holds M) (t.enc.bot.holds M) (t.enc.val.eval M)
  | .const z => by
    cases z using WithBotTop.rec <;> simp [Term.enc, Term.eval, IForm.holds, ITerm.eval, decodeE]
  | .var x => by
    simp only [Term.enc, Term.eval, IForm.holds, ITerm.eval, IModel.decode, decodeE]
    cases M.notTop x <;> cases M.notBot x <;> simp
  | .add a b => by
    obtain ⟨xa, ha⟩ := solution M a
    obtain ⟨xb, hb⟩ := solution M b
    simp only [Term.enc, Term.eval, IForm.holds, ITerm.eval, ha, hb]
    generalize a.enc.top.holds M = Ta, a.enc.bot.holds M = Ba, b.enc.top.holds M = Tb,
      b.enc.bot.holds M = Bb at *
    cases Ta <;> cases Ba <;> cases Tb <;> cases Bb <;>
      simp_all [decodeE, coe_add_coe, EInt.add_top, EInt.top_add]
  | .neg a => by
    obtain ⟨xa, ha⟩ := solution M a
    simp only [Term.enc, Term.eval, ITerm.eval, ha]
    generalize a.enc.top.holds M = Ta, a.enc.bot.holds M = Ba at *
    cases Ta <;> cases Ba <;> simp_all [decodeE, negE]
  | .smul c a => by
    obtain ⟨xa, ha⟩ := solution M a
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have hc' : ¬0 < c := by omega
      simp only [Term.enc, Term.eval, ha, if_neg hc', if_pos hc, smulE]
      generalize a.enc.top.holds M = Ta, a.enc.bot.holds M = Ba at *
      cases Ta <;> cases Ba <;> simp_all [decodeE, ITerm.eval]
    · simp only [Term.enc, Term.eval, ha, smulE]
      generalize a.enc.top.holds M = Ta, a.enc.bot.holds M = Ba at *
      cases Ta <;> cases Ba <;> simp_all [decodeE, ITerm.eval, IForm.holds] <;> rfl
    · have hc' : ¬c < 0 := by omega
      simp only [Term.enc, Term.eval, ha, if_neg hc', if_pos hc, smulE]
      generalize a.enc.top.holds M = Ta, a.enc.bot.holds M = Ba at *
      cases Ta <;> cases Ba <;> simp_all [decodeE, ITerm.eval]
  | .max a b => by
    obtain ⟨xa, ha⟩ := solution M a
    obtain ⟨xb, hb⟩ := solution M b
    simp only [Term.enc, Term.eval, IForm.holds, ITerm.eval, ha, hb]
    generalize a.enc.top.holds M = Ta, a.enc.bot.holds M = Ba, b.enc.top.holds M = Tb,
      b.enc.bot.holds M = Bb at *
    cases Ta <;> cases Ba <;> cases Tb <;> cases Bb <;> simp_all [decodeE, max_def]; split <;> rfl
  | .min a b => by
    obtain ⟨xa, ha⟩ := solution M a
    obtain ⟨xb, hb⟩ := solution M b
    simp only [Term.enc, Term.eval, IForm.holds, ITerm.eval, ha, hb]
    generalize a.enc.top.holds M = Ta, a.enc.bot.holds M = Ba, b.enc.top.holds M = Tb,
      b.enc.bot.holds M = Bb at *
    cases Ta <;> cases Ba <;> cases Tb <;> cases Bb <;> simp_all [decodeE, min_def]; split <;> rfl
end Term
end Fpy.DigitBound
