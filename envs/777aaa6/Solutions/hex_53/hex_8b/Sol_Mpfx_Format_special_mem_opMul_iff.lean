-- Prove2me | solution 1 for Mpfx.Format.special_mem_opMul_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:00:26.05457+00:00
-- url     : https://prove2.me/submissions/b778a235-8f90-4b15-9157-42f0b99e82a6

import Definitions.hex_fe.hex_e7.Def_Mpfx_Format_Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Nat.Log
import Definitions.hex_25.hex_b4.Def_Mpfx_Format_Inference
import Theorems.hex_50.hex_99.Thm_Mpfx_Format_mem_toSet
import Theorems.hex_05.hex_68.Thm_Mpfx_WithSpecial_finite_mul_finite
import Theorems.hex_95.hex_cc.Thm_Mpfx_WithSpecial_nan_mul
import Theorems.hex_65.hex_b2.Thm_Mpfx_WithSpecial_mul_nan
import Theorems.hex_9a.hex_aa.Thm_Mpfx_WithSpecial_inf_mul_inf
import Theorems.hex_d1.hex_a1.Thm_Mpfx_WithSpecial_inf_mul_finite
import Theorems.hex_c4.hex_98.Thm_Mpfx_WithSpecial_finite_mul_inf
import Theorems.hex_ef.hex_79.Thm_Mpfx_WithSpecial_finite_add_finite
import Theorems.hex_df.hex_1b.Thm_Mpfx_WithSpecial_nan_add
import Theorems.hex_09.hex_40.Thm_Mpfx_WithSpecial_add_nan
import Theorems.hex_4a.hex_25.Thm_Mpfx_WithSpecial_inf_add_inf
import Theorems.hex_c2.hex_2f.Thm_Mpfx_WithSpecial_inf_add_finite
import Theorems.hex_2a.hex_75.Thm_Mpfx_WithSpecial_finite_add_inf
import Theorems.hex_15.hex_00.Thm_Mpfx_WithSpecial_neg_def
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
import Theorems.hex_ff.hex_0b.Thm_Mpfx_FiniteFormat_unbounded_b
import Theorems.hex_2e.hex_f2.Thm_Mpfx_FiniteFormat_unbounded_canonicalExp
import Theorems.hex_0b.hex_0d.Thm_Mpfx_FiniteFormat_unbounded_exp
import Theorems.hex_6b.hex_b6.Thm_Mpfx_FiniteFormat_unbounded_p
import Theorems.hex_ad.hex_82.Thm_Mpfx_FiniteFormat_unbounded_toFormat
import Theorems.hex_05.hex_e3.Thm_Mpfx_FiniteFormat_unbounded_unbounded
import Theorems.hex_29.hex_b3.Thm_Mpfx_FiniteFormat_zero_mem
import Theorems.hex_f3.hex_91.Thm_Mpfx_Format_Nontrivial_exists_sign
import Theorems.hex_ea.hex_02.Thm_Mpfx_Format_boundOK_neg_iff
import Theorems.hex_9d.hex_ec.Thm_Mpfx_Format_boundOK_zero
import Theorems.hex_34.hex_df.Thm_Mpfx_Format_finite_mem_values
import Theorems.hex_d1.hex_73.Thm_Mpfx_Format_special_mem_values
import Theorems.hex_94.hex_0d.Thm_Mpfx_Format_unbounded_b
import Theorems.hex_45.hex_01.Thm_Mpfx_Format_unbounded_exp
import Theorems.hex_48.hex_2a.Thm_Mpfx_Format_unbounded_p
import Theorems.hex_39.hex_a4.Thm_Mpfx_Format_unbounded_specials
import Theorems.hex_a4.hex_bd.Thm_Mpfx_Format_unbounded_unbounded
import Theorems.hex_0b.hex_97.Thm_Mpfx_Format_zero_mem
import Theorems.hex_72.hex_cf.Thm_Mpfx_Special_neg_neg
import Theorems.hex_58.hex_fb.Thm_Mpfx_WithSpecial_neg_finite
import Theorems.hex_c8.hex_bd.Thm_Mpfx_WithSpecial_neg_neg
import Theorems.hex_4e.hex_9a.Thm_Mpfx_WithSpecial_neg_special
import Theorems.hex_2d.hex_a5.Thm_Mpfx_WithSpecial_toReal_finite
import Theorems.hex_c8.hex_90.Thm_Mpfx_WithSpecial_toReal_special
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


attribute [local simp] Mpfx.Format.mem_toSet
attribute [local simp] Mpfx.WithSpecial.finite_mul_finite
attribute [local simp] Mpfx.WithSpecial.nan_mul
attribute [local simp] Mpfx.WithSpecial.mul_nan
attribute [local simp] Mpfx.WithSpecial.inf_mul_inf
attribute [local simp] Mpfx.WithSpecial.inf_mul_finite
attribute [local simp] Mpfx.WithSpecial.finite_mul_inf
attribute [local simp] Mpfx.WithSpecial.finite_add_finite
attribute [local simp] Mpfx.WithSpecial.nan_add
attribute [local simp] Mpfx.WithSpecial.add_nan
attribute [local simp] Mpfx.WithSpecial.inf_add_inf
attribute [local simp] Mpfx.WithSpecial.inf_add_finite
attribute [local simp] Mpfx.WithSpecial.finite_add_inf
attribute [local simp] Mpfx.WithSpecial.neg_def

set_option autoImplicit true
open Mpfx
open Mpfx.Format
open scoped Pointwise
namespace Mpfx.Format
theorem _root_.solution {F₁ F₂ : Format} {s : Special} :
    s ∈ (opMul F₁ F₂).specials ↔
      ∃ u ∈ F₁.values, ∃ v ∈ F₂.values, u * v = .special s := by
  constructor
  · intro h
    cases s with
    | nan =>
      rcases h with h | h | ⟨a, h⟩ | ⟨b, h⟩
      · exact ⟨.special .nan, h, .finite 0, F₂.zero_mem, WithSpecial.nan_mul _⟩
      · exact ⟨.finite 0, F₁.zero_mem, .special .nan, h, WithSpecial.mul_nan _⟩
      · exact ⟨.special (.inf a), h, .finite 0, F₂.zero_mem, by simp⟩
      · exact ⟨.finite 0, F₁.zero_mem, .special (.inf b), h, by simp⟩
    | inf s =>
      obtain ⟨a, b, rfl, ⟨ha, hb | hb⟩ | ⟨ha, hb⟩⟩ := h
      · exact ⟨.special (.inf a), ha, .special (.inf b), hb, rfl⟩
      · obtain ⟨y, hy, hy0, hsy⟩ := hb.exists_sign b
        exact ⟨.special (.inf a), ha, .finite y, hy, by simp [hy0, hsy]⟩
      · obtain ⟨x, hx, hx0, hsx⟩ := ha.exists_sign a
        exact ⟨.finite x, hx, .special (.inf b), hb, by simp [hx0, hsx, Bool.xor_comm]⟩
  · rintro ⟨u, hu, v, hv, h⟩
    rcases u with x | (a | _) <;> rcases v with y | (b | _) <;>
      simp only [WithSpecial.finite_mul_finite, WithSpecial.finite_mul_inf,
        WithSpecial.inf_mul_finite, WithSpecial.inf_mul_inf, WithSpecial.nan_mul,
        WithSpecial.mul_nan] at h <;>
      (try split_ifs at h with hx) <;> cases h
    · exact Or.inr (Or.inr (Or.inr ⟨b, hv⟩))
    · exact ⟨decide ((x : ℚ) < 0), b, Bool.xor_comm _ _, Or.inr ⟨⟨x, hu, hx⟩, hv⟩⟩
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr (Or.inl ⟨a, hu⟩))
    · exact ⟨a, _, rfl, Or.inl ⟨hu, Or.inr ⟨y, hv, hx⟩⟩⟩
    · exact ⟨a, b, rfl, Or.inl ⟨hu, Or.inl hv⟩⟩
    · exact Or.inr (Or.inl hv)
    all_goals exact Or.inl hu
end Mpfx.Format
