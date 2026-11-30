-- Prove2me | solution 1 for Fpy.Atom.reals_narrow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:35:03.697184+00:00
-- url     : https://prove2.me/submissions/4d32217e-9795-44b7-96fa-9910dfda2bcd

import Definitions.hex_be.hex_1e.Def_Fpy_FormatInference_Ops
import Definitions.hex_cb.hex_fd.Def_Fpy_FormatInference_Sound
import Definitions.hex_4c.hex_c6.Def_Fpy_FormatInference_Refine
import Theorems.hex_f5.hex_8c.Thm_Fpy_boundOK_min
import Theorems.hex_54.hex_e8.Thm_Fpy_quantumAtLeast_of_le_log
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
import Theorems.hex_50.hex_99.Thm_Mpfx_Format_mem_toSet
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
import Theorems.hex_09.hex_40.Thm_Mpfx_WithSpecial_add_nan
import Theorems.hex_ef.hex_79.Thm_Mpfx_WithSpecial_finite_add_finite
import Theorems.hex_2a.hex_75.Thm_Mpfx_WithSpecial_finite_add_inf
import Theorems.hex_05.hex_68.Thm_Mpfx_WithSpecial_finite_mul_finite
import Theorems.hex_c4.hex_98.Thm_Mpfx_WithSpecial_finite_mul_inf
import Theorems.hex_c2.hex_2f.Thm_Mpfx_WithSpecial_inf_add_finite
import Theorems.hex_4a.hex_25.Thm_Mpfx_WithSpecial_inf_add_inf
import Theorems.hex_d1.hex_a1.Thm_Mpfx_WithSpecial_inf_mul_finite
import Theorems.hex_9a.hex_aa.Thm_Mpfx_WithSpecial_inf_mul_inf
import Theorems.hex_65.hex_b2.Thm_Mpfx_WithSpecial_mul_nan
import Theorems.hex_df.hex_1b.Thm_Mpfx_WithSpecial_nan_add
import Theorems.hex_95.hex_cc.Thm_Mpfx_WithSpecial_nan_mul
import Theorems.hex_15.hex_00.Thm_Mpfx_WithSpecial_neg_def
import Theorems.hex_58.hex_fb.Thm_Mpfx_WithSpecial_neg_finite
import Theorems.hex_c8.hex_bd.Thm_Mpfx_WithSpecial_neg_neg
import Theorems.hex_4e.hex_9a.Thm_Mpfx_WithSpecial_neg_special
import Theorems.hex_2d.hex_a5.Thm_Mpfx_WithSpecial_toReal_finite
import Theorems.hex_c8.hex_90.Thm_Mpfx_WithSpecial_toReal_special
import Theorems.hex_b1.hex_dc.Thm_Mpfx_rnd_special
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
attribute [local simp] Mpfx.Format.mem_toSet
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
attribute [local simp] Mpfx.WithSpecial.add_nan
attribute [local simp] Mpfx.WithSpecial.finite_add_finite
attribute [local simp] Mpfx.WithSpecial.finite_add_inf
attribute [local simp] Mpfx.WithSpecial.finite_mul_finite
attribute [local simp] Mpfx.WithSpecial.finite_mul_inf
attribute [local simp] Mpfx.WithSpecial.inf_add_finite
attribute [local simp] Mpfx.WithSpecial.inf_add_inf
attribute [local simp] Mpfx.WithSpecial.inf_mul_finite
attribute [local simp] Mpfx.WithSpecial.inf_mul_inf
attribute [local simp] Mpfx.WithSpecial.mul_nan
attribute [local simp] Mpfx.WithSpecial.nan_add
attribute [local simp] Mpfx.WithSpecial.nan_mul
attribute [local simp] Mpfx.WithSpecial.neg_def
attribute [local simp] Mpfx.WithSpecial.neg_finite
attribute [local simp] Mpfx.WithSpecial.neg_neg
attribute [local simp] Mpfx.WithSpecial.neg_special
attribute [local simp] Mpfx.WithSpecial.toReal_finite
attribute [local simp] Mpfx.WithSpecial.toReal_special
attribute [local simp] Mpfx.rnd_special



set_option autoImplicit true
open Fpy
open Mpfx
variable {decode : List (Label × Val) → Option RoundCtx}
variable {Φ : Program (fpy decode)}
namespace Fpy
namespace Atom
theorem _root_.solution {a : Atom} {b : Bool} {F : Format} {u : Num} (hu : u ∈ F.reals)
    (ha : a.Holds u b) : u ∈ (a.narrow b F).reals := by
  unfold Atom.narrow
  split
  · next r hg hc =>
    split
    · next h =>
      obtain ⟨w, hw, rfl⟩ := hu
      refine ⟨w, ?_, rfl⟩
      cases w with
      | special s => exact hw
      | finite d' =>
        refine ⟨hw.1, hw.2.1, boundOK_min hw.2.2 ?_⟩
        have hle := h.1 |(d' : ℝ)| (by simpa [Atom.Holds, hg, Lhs.eval, Num.abs] using ha)
        rw [← Classical.choose_spec h.2] at hle
        exact_mod_cast hle
    · exact hu
  · next r hg hc =>
    split
    · next h =>
      obtain ⟨w, hw, rfl⟩ := hu
      refine ⟨w, ?_, rfl⟩
      cases w with
      | special s => unfold narrowLogb; split <;> exact hw
      | finite d' =>
        have hlog : a.CmpHolds (Num.logb (.finite (d' : ℝ))) b := by
          simpa [Atom.Holds, hg, Lhs.eval] using ha
        by_cases hd : (d' : ℝ) = 0
        · simp only [Num.logb, hd, if_true] at hlog
          exact absurd hlog h.1
        · simp only [Num.logb, hd, if_false] at hlog
          have hk : ⌈r⌉ ≤ Int.log 2 |(d' : ℝ)| := Int.ceil_le.mpr (h.2 _ hlog)
          unfold narrowLogb
          split
          · exact hw
          · next hp =>
            have hp' : F.p = ((F.p.toNat : ℕ) : Prec) := (ENat.coe_toNat hp).symm
            have hq := quantumAtLeast_of_le_log (hp' ▸ hw.1) hd hk
            refine ⟨hw.1, ?_, hw.2.2⟩
            change Dyadic.quantumAtLeast (max F.exp _) d'
            rcases max_choice F.exp ((⌈r⌉ - F.p.toNat + 1 : ℤ) : QExp) with h' | h' <;> rw [h']
            · exact hw.2.1
            · exact hq
    · exact hu
  · exact hu
end Atom
end Fpy
