-- Prove2me | solution 1 for Fpy.DigitBound.copy_num
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:46:44.214239+00:00
-- url     : https://prove2.me/submissions/9ddc51c0-69a6-4a61-93b0-b5d9ff09b7c8

import Definitions.hex_11.hex_d6.Def_Fpy_DigitBound_Basic
import Definitions.hex_9b.hex_7d.Def_Fpy_DigitBound_Copy
import Theorems.hex_bb.hex_9c.Thm_Fpy_DigitBound_Con_P_copy
import Theorems.hex_56.hex_45.Thm_Fpy_DigitBound_mem_copyCons
import Theorems.hex_07.hex_b0.Thm_Fpy_DigitBound_Con_dep
import Theorems.hex_5f.hex_ec.Thm_Fpy_DigitBound_Term_eval_congr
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
import Theorems.hex_f2.hex_18.Thm_Mpfx_FiniteFormat_IsEven_neg_iff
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
namespace Fpy.DigitBound
theorem _root_.solution {Ψg : List Con} {a b n : ℕ} {l m : Term} {τ : Option Term} (hab : a ≤ b)
    (hbn : b ≤ n) (hl : l.Below b) (hm : m.Below b) (hτ : ∀ t ∈ τ, t.Below b) :
    DVal.Copy n (n + (b - a)) Ψg (copyCons Ψg a b n (hab.trans hbn)) (.num l m τ) a
      (.num (l.rename (shift a b n)) (m.rename (shift a b n))
        (τ.map (Term.rename (shift a b n)))) := by
  intro _ ι ι₀ v _ h₀ hs₀ hd
  let ι' : Asgn := fun x => if n ≤ x ∧ x < n + (b - a) then ι₀ (x - n + a) else ι x
  have key : ∀ x < b, ι' (shift a b n x) = ι₀ x := by
    intro x hx
    by_cases ha : a ≤ x
    · have hs : shift a b n x = x - a + n := if_pos ⟨ha, hx⟩
      simp only [ι', hs]
      rw [if_pos (by omega)]
      congr 1; omega
    · have hs : shift a b n x = x := if_neg (by omega)
      simp only [ι', hs]
      rw [if_neg (by omega)]
      exact h₀ x (by omega)
  have hev : ∀ t : Term, t.Below b → (t.rename (shift a b n)).eval ι' = t.eval ι₀ := fun t ht =>
    (Term.eval_rename _ _ t).trans (Term.eval_congr (fun x hx => key x hx) ht)
  refine ⟨ι', fun x hx => ?_, fun c hc => ?_, ?_⟩
  · simp only [ι']
    rw [if_neg (by omega)]
  · obtain ⟨c₀, hc₀, hc₀', rfl⟩ := mem_copyCons hc
    exact Con.P_copy.mpr (c₀.dep (fun x hx => (key x (by omega)).symm) (hs₀ c₀ hc₀))
  · cases hd with
    | num hu =>
      refine .num (hu.imp id fun ⟨hl', hm', ht'⟩ => ⟨?_, ?_, fun t ht => ?_⟩)
      · rw [hev l hl, hl']
      · rw [hev m hm, hm']
      · obtain ⟨t₀, ht₀, rfl⟩ := Option.mem_map.mp ht
        rw [hev t₀ (hτ t₀ ht₀), ht' t₀ ht₀]
end Fpy.DigitBound
