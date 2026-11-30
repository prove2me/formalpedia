-- Prove2me | solution 1 for Mpfx.rndSqrt_expFinite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:54:50.07339+00:00
-- url     : https://prove2.me/submissions/163cdfad-79cd-4afd-a7e9-f33f6a15a9a7

import Definitions.hex_17.hex_e0.Def_Mpfx_Format_CanonicalExp
import Definitions.hex_23.hex_43.Def_Mpfx_DoubleRounding_NearestMidpoint
import Definitions.hex_ac.hex_5b.Def_Mpfx_DoubleRounding_Basic
import Definitions.hex_9c.hex_b7.Def_Mpfx_DoubleRounding_Sqrt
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
import Theorems.hex_3e.hex_02.Thm_Mpfx_Dyadic_le_log_of_quantum
import Theorems.hex_dc.hex_95.Thm_Mpfx_Dyadic_precisionAtMost_neg_iff
import Theorems.hex_10.hex_65.Thm_Mpfx_Dyadic_precisionAtMost_top
import Theorems.hex_a3.hex_6b.Thm_Mpfx_Dyadic_quantumAtLeast_bot
import Theorems.hex_9d.hex_6a.Thm_Mpfx_Dyadic_quantumAtLeast_neg_iff
import Theorems.hex_f2.hex_18.Thm_Mpfx_FiniteFormat_IsEven_neg_iff
import Theorems.hex_ee.hex_dc.Thm_Mpfx_FiniteFormat_IsOdd_neg_iff
import Theorems.hex_e8.hex_0a.Thm_Mpfx_FiniteFormat_extend_toFormat
import Theorems.hex_2e.hex_62.Thm_Mpfx_FiniteFormat_isEven_zero
import Theorems.hex_f6.hex_2e.Thm_Mpfx_FiniteFormat_p_pos
import Theorems.hex_ff.hex_0b.Thm_Mpfx_FiniteFormat_unbounded_b
import Theorems.hex_2e.hex_f2.Thm_Mpfx_FiniteFormat_unbounded_canonicalExp
import Theorems.hex_0b.hex_0d.Thm_Mpfx_FiniteFormat_unbounded_exp
import Theorems.hex_10.hex_2d.Thm_Mpfx_FiniteFormat_unbounded_isUndefined
import Theorems.hex_6b.hex_b6.Thm_Mpfx_FiniteFormat_unbounded_p
import Theorems.hex_ad.hex_82.Thm_Mpfx_FiniteFormat_unbounded_toFormat
import Theorems.hex_05.hex_e3.Thm_Mpfx_FiniteFormat_unbounded_unbounded
import Theorems.hex_29.hex_b3.Thm_Mpfx_FiniteFormat_zero_mem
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
import Theorems.hex_0b.hex_97.Thm_Mpfx_Format_zero_mem
import Theorems.hex_0b.hex_d0.Thm_Mpfx_IsFaithfulRound_mul_nonneg
import Theorems.hex_72.hex_cf.Thm_Mpfx_Special_neg_neg
import Theorems.hex_58.hex_fb.Thm_Mpfx_WithSpecial_neg_finite
import Theorems.hex_c8.hex_bd.Thm_Mpfx_WithSpecial_neg_neg
import Theorems.hex_4e.hex_9a.Thm_Mpfx_WithSpecial_neg_special
import Theorems.hex_2d.hex_a5.Thm_Mpfx_WithSpecial_toReal_finite
import Theorems.hex_c8.hex_90.Thm_Mpfx_WithSpecial_toReal_special
import Theorems.hex_7e.hex_ff.Thm_Mpfx_canonicalExp_expFinite
import Theorems.hex_45.hex_d0.Thm_Mpfx_exists_canonical_rep
import Theorems.hex_33.hex_c0.Thm_Mpfx_rndDown_add_ulp_le
import Theorems.hex_10.hex_57.Thm_Mpfx_rndDown_eq
import Theorems.hex_3b.hex_49.Thm_Mpfx_rndDown_le
import Theorems.hex_36.hex_92.Thm_Mpfx_rndDown_zero
import Theorems.hex_cd.hex_c3.Thm_Mpfx_rndExact
import Theorems.hex_78.hex_62.Thm_Mpfx_rndUp_zero
import Theorems.hex_b1.hex_dc.Thm_Mpfx_rnd_special
import Theorems.hex_45.hex_dd.Thm_Mpfx_round_round_mid_cases
import Theorems.hex_20.hex_ad.Thm_Mpfx_two_zpow_half
import Theorems.hex_c2.hex_c5.Thm_Mpfx_ulp_neg
import Theorems.hex_32.hex_53.Thm_Mpfx_ulp_of_ne_zero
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
attribute [local simp] Mpfx.rndDown_zero
attribute [local simp] Mpfx.rndUp_zero
attribute [local simp] Mpfx.rnd_special
attribute [local simp] Mpfx.ulp_neg


section
namespace Mpfx
private theorem log_sqrt_bounds {x : ℝ} (hx : 0 < x) :
    2 * Int.log 2 (Real.sqrt x) ≤ Int.log 2 x ∧
      Int.log 2 x ≤ 2 * Int.log 2 (Real.sqrt x) + 1 := by
  set L := Int.log 2 (Real.sqrt x) with hL
  have hne : (2 : ℝ) ≠ 0 := by norm_num
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  -- `2^L ≤ √x < 2^(L+1)` (definition of `Int.log`)
  have hlo : (2 : ℝ) ^ L ≤ Real.sqrt x := by
    have := Int.zpow_log_le_self (b := 2) (by norm_num) hsx
    rw [← hL] at this; exact_mod_cast this
  have hhi : Real.sqrt x < (2 : ℝ) ^ (L + 1) := by
    have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) (Real.sqrt x)
    rw [← hL] at this; exact_mod_cast this
  -- square: `2^(2L) ≤ x < 2^(2L+2)`
  have hx_lo : (2 : ℝ) ^ (2 * L) ≤ x := by
    have he : ((2 : ℝ) ^ L) ^ 2 = (2 : ℝ) ^ (2 * L) := by
      rw [pow_two, ← zpow_add₀ hne]; congr 1; ring
    have h : ((2 : ℝ) ^ L) ^ 2 ≤ (Real.sqrt x) ^ 2 := by gcongr
    rw [he, hsq] at h; exact h
  have hx_hi : x < (2 : ℝ) ^ (2 * L + 2) := by
    have he : ((2 : ℝ) ^ (L + 1)) ^ 2 = (2 : ℝ) ^ (2 * L + 2) := by
      rw [pow_two, ← zpow_add₀ hne]; congr 1; ring
    have h : (Real.sqrt x) ^ 2 < ((2 : ℝ) ^ (L + 1)) ^ 2 := by gcongr
    rw [hsq, he] at h; exact h
  -- read off `Int.log 2 x`
  have h1 : 2 * L ≤ Int.log 2 x :=
    (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hx).mp (by exact_mod_cast hx_lo)
  have h2 : Int.log 2 x < 2 * L + 2 :=
    (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hx).mp (by exact_mod_cast hx_hi)
  omega
private theorem round_round_sqrt_aux {F₁ F₂ : FiniteFormat} {x : ℝ} (hx : 0 < x)
    (hxrep : ∃ mx : ℤ, x = (mx : ℝ) * (2 : ℝ) ^ (F₁.canonicalExp x))
    (hf1 : 2 * F₁.canonicalExp (Real.sqrt x) ≤ F₁.canonicalExp x)
    (hle : F₁.canonicalExp (Real.sqrt x) ≤ Int.log 2 (Real.sqrt x) + 1)
    (hquant : F₂.canonicalExp (Real.sqrt x) + Int.log 2 (Real.sqrt x) + 1
                ≤ 2 * F₁.canonicalExp (Real.sqrt x) - 2) :
    ulp F₂ (Real.sqrt x) / 2 < |Real.sqrt x - midp F₁ (Real.sqrt x)| := by
  set s := Real.sqrt x
  have hne : (2 : ℝ) ≠ 0 := by norm_num
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hx
  have hsq : s ^ 2 = x := Real.sq_sqrt hx.le
  set e₁ := F₁.canonicalExp s with he₁
  set e₂ := F₂.canonicalExp s with he₂
  set k := Int.log 2 s with hk
  have he₂_le : e₂ ≤ e₁ - 2 := by omega
  have hu1_pos : (0 : ℝ) < (2 : ℝ) ^ e₁ := zpow_pos (by norm_num) _
  have hu2_pos : (0 : ℝ) < (2 : ℝ) ^ e₂ := zpow_pos (by norm_num) _
  -- binade of `s`
  have hk_hi : s < (2 : ℝ) ^ (k + 1) := by
    have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) s
    rw [← hk] at this; exact_mod_cast this
  -- `a = rndDown₁ s = ma · 2^e₁`
  set ma : ℤ := ⌊s * (2 : ℝ) ^ (-e₁)⌋ with hma
  set a : ℝ := (ma : ℝ) * (2 : ℝ) ^ e₁ with ha
  have ha_eq : (rndDown F₁ s : ℝ) = a := by
    rw [rndDown_eq, Dyadic.coe_ofIntZpow, ← he₁, ← hma]
  have hma_nonneg : 0 ≤ ma := Int.floor_nonneg.mpr (by positivity)
  have ha_nonneg : 0 ≤ a := by
    rw [ha]; exact mul_nonneg (by exact_mod_cast hma_nonneg) hu1_pos.le
  have ha_le : a ≤ s := ha_eq ▸ rndDown_le F₁ s
  have hk_hi_a : a < (2 : ℝ) ^ (k + 1) := lt_of_le_of_lt ha_le hk_hi
  -- make `ma`/`a` opaque so later `linarith`/`ring` don't unfold `⌊·⌋`
  clear_value ma a
  -- `a + u₁ ≤ 2^(k+1)` (the round-down plus its ulp stays under the binade top)
  have ha_top : a + (2 : ℝ) ^ e₁ ≤ (2 : ℝ) ^ (k + 1) := by
    have h := rndDown_add_ulp_le F₁ hs_pos hle
    rwa [ha_eq, ulp_of_ne_zero F₁ hs_pos.ne'] at h
  -- `u₂ ≤ u₁/2`
  have hu2_le_half : (2 : ℝ) ^ e₂ ≤ (2 : ℝ) ^ e₁ / 2 := by
    have h1 : (2 : ℝ) ^ e₂ ≤ (2 : ℝ) ^ (e₁ - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [h1, two_zpow_half e₁]
  -- quantitative bound `u₂·2^(k+1) ≤ u₁²/4`
  have hqbound : (2 : ℝ) ^ e₂ * (2 : ℝ) ^ (k + 1) ≤ ((2 : ℝ) ^ e₁) ^ 2 / 4 := by
    have h1 : (2 : ℝ) ^ e₂ * (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (e₂ + (k + 1)) := by
      rw [← zpow_add₀ hne]
    have h2 : (2 : ℝ) ^ (e₂ + (k + 1)) ≤ (2 : ℝ) ^ (2 * e₁ - 2) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ (2 * e₁ - 2) = ((2 : ℝ) ^ e₁) ^ 2 / 4 := by
      rw [show (2 * e₁ - 2 : ℤ) = e₁ + e₁ + (-2) from by ring, zpow_add₀ hne, zpow_add₀ hne,
          show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 from by norm_num, pow_two]; ring
    rw [h1]; linarith [h2, h3]
  by_contra hcon
  rw [not_lt] at hcon
  have hmidp : midp F₁ s = a + (2 : ℝ) ^ e₁ / 2 := by
    rw [midp, ulp_of_ne_zero F₁ hs_pos.ne', ha_eq, ← he₁]
  rw [show ulp F₂ s = (2 : ℝ) ^ e₂ from by rw [ulp_of_ne_zero F₂ hs_pos.ne', ← he₂],
    hmidp, abs_le] at hcon
  -- `a + ½(u₁−u₂) ≤ s ≤ a + ½(u₁+u₂)`
  have hsl : a + ((2 : ℝ) ^ e₁ - (2 : ℝ) ^ e₂) / 2 ≤ s := by linarith [hcon.1]
  have hsr : s ≤ a + ((2 : ℝ) ^ e₁ + (2 : ℝ) ^ e₂) / 2 := by linarith [hcon.2]
  have hb_nonneg : 0 ≤ a + ((2 : ℝ) ^ e₁ - (2 : ℝ) ^ e₂) / 2 := by
    have : (2 : ℝ) ^ e₂ ≤ (2 : ℝ) ^ e₁ := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [ha_nonneg]
  -- square to bound `x`
  have hlow : (a + ((2 : ℝ) ^ e₁ - (2 : ℝ) ^ e₂) / 2) ^ 2 ≤ x := by
    rw [← hsq]; gcongr
  have hupp : x ≤ (a + ((2 : ℝ) ^ e₁ + (2 : ℝ) ^ e₂) / 2) ^ 2 := by
    rw [← hsq]; gcongr
  set A : ℝ := a ^ 2 + (2 : ℝ) ^ e₁ * a with hAdef
  set M : ℝ := (2 : ℝ) ^ (2 * e₁) with hMdef
  have hMpos : (0 : ℝ) < M := zpow_pos (by norm_num) _
  have hMu1 : M = ((2 : ℝ) ^ e₁) ^ 2 := by
    rw [hMdef, pow_two, show (2 * e₁ : ℤ) = e₁ + e₁ from by ring, zpow_add₀ hne]
  clear_value A M
  -- lower / upper separations
  have hHl' : (2 : ℝ) ^ e₂ * a < (((2 : ℝ) ^ e₁ - (2 : ℝ) ^ e₂) / 2) ^ 2 := by
    have haU : a + (2 : ℝ) ^ e₁ / 2 < (2 : ℝ) ^ (k + 1) := by linarith [ha_top, hu1_pos]
    have hbound1 : (2 : ℝ) ^ e₂ * (a + (2 : ℝ) ^ e₁ / 2) < ((2 : ℝ) ^ e₁) ^ 2 / 4 := by
      have := mul_lt_mul_of_pos_left haU hu2_pos
      linarith [this, hqbound]
    nlinarith [hbound1, sq_nonneg ((2 : ℝ) ^ e₂)]
  have hbound2 : (2 : ℝ) ^ e₂ * a < ((2 : ℝ) ^ e₁) ^ 2 / 4 := by
    have := mul_lt_mul_of_pos_left hk_hi_a hu2_pos
    linarith [this, hqbound]
  have hIII : (2 : ℝ) ^ e₂ * a + (((2 : ℝ) ^ e₁ + (2 : ℝ) ^ e₂) / 2) ^ 2 < M := by
    rw [hMu1]
    nlinarith [hbound2, hu2_le_half, hu1_pos, hu2_pos]
  -- `A < x < A + M`
  have hpos : A < x := by
    have e : (a + ((2 : ℝ) ^ e₁ - (2 : ℝ) ^ e₂) / 2) ^ 2
        = A - (2 : ℝ) ^ e₂ * a + (((2 : ℝ) ^ e₁ - (2 : ℝ) ^ e₂) / 2) ^ 2 := by rw [hAdef]; ring
    linarith [hlow, hHl', e]
  have hupp'x : x < A + M := by
    have e : (a + ((2 : ℝ) ^ e₁ + (2 : ℝ) ^ e₂) / 2) ^ 2
        = A + ((2 : ℝ) ^ e₂ * a + (((2 : ℝ) ^ e₁ + (2 : ℝ) ^ e₂) / 2) ^ 2) := by rw [hAdef]; ring
    linarith [hupp, hIII, e]
  -- divisibility: `A` and `x` are integer multiples of `M = 2^(2e₁)`
  have hAeq : A = ((ma * (ma + 1) : ℤ) : ℝ) * M := by
    rw [hAdef, ha, hMdef, show (2 * e₁ : ℤ) = e₁ + e₁ from by ring, zpow_add₀ hne]
    push_cast; ring
  have hxdvis : ∃ X : ℤ, x = (X : ℝ) * M := by
    obtain ⟨mx, hmx⟩ := hxrep
    have hd : (0 : ℤ) ≤ F₁.canonicalExp x - 2 * e₁ := by omega
    refine ⟨mx * 2 ^ (F₁.canonicalExp x - 2 * e₁).toNat, ?_⟩
    have key : ((mx * 2 ^ (F₁.canonicalExp x - 2 * e₁).toNat : ℤ) : ℝ) * M
        = (mx : ℝ) * (2 : ℝ) ^ F₁.canonicalExp x := by
      rw [hMdef]; push_cast
      rw [mul_assoc, ← zpow_natCast (2 : ℝ) (F₁.canonicalExp x - 2 * e₁).toNat,
          Int.toNat_of_nonneg hd, ← zpow_add₀ hne,
          show (F₁.canonicalExp x - 2 * e₁) + 2 * e₁ = F₁.canonicalExp x from by ring]
    rw [key]; exact hmx
  obtain ⟨X, hX⟩ := hxdvis
  rw [hAeq, hX] at hpos hupp'x
  have h1 : ma * (ma + 1) < X := by
    have := lt_of_mul_lt_mul_right hpos hMpos.le; exact_mod_cast this
  have h2 : X ≤ ma * (ma + 1) := by
    have he : ((ma * (ma + 1) : ℤ) : ℝ) * M + M = (((ma * (ma + 1) + 1 : ℤ)) : ℝ) * M := by
      push_cast; ring
    rw [he] at hupp'x
    have : X < ma * (ma + 1) + 1 := by
      have := lt_of_mul_lt_mul_right hupp'x hMpos.le; exact_mod_cast this
    omega
  omega
private theorem rndSqrt_core {F₁ F₂ : FiniteFormat} {tb₁ tb₂ : TieBreak} {x : ℝ}
    (hx : 0 < x)
    (hundef₁ : ¬ F₁.IsUndefined (.nearest tb₁))
    (hxrep : ∃ mx : ℤ, x = (mx : ℝ) * (2 : ℝ) ^ (F₁.canonicalExp x))
    (hf1 : 2 * F₁.canonicalExp (Real.sqrt x) ≤ F₁.canonicalExp x)
    (hle : F₁.canonicalExp (Real.sqrt x) ≤ Int.log 2 (Real.sqrt x) + 1)
    (hquant : F₂.canonicalExp (Real.sqrt x) + Int.log 2 (Real.sqrt x) + 1
                ≤ 2 * F₁.canonicalExp (Real.sqrt x) - 2)
    {z w : Dyadic}
    (hz : RoundsFinite F₂.unbounded (.nearest tb₂) (Real.sqrt x) z)
    (hw : RoundsFinite F₁.unbounded (.nearest tb₁) (z : ℝ) w) :
    RoundsFinite F₁.unbounded (.nearest tb₁) (Real.sqrt x) w :=
  round_round_mid_cases hundef₁ (Real.sqrt_pos.mpr hx) (by omega) hle hz hw
    (fun hmid => absurd hmid (not_le.mpr (round_round_sqrt_aux hx hxrep hf1 hle hquant)))
private theorem rndSqrt_of {F₁ F₂ : FiniteFormat} {tb₁ tb₂ : TieBreak} {p₁ : ℕ}
    (hp₁ : F₁.p = (p₁ : Prec)) (hundef₁ : ¬ F₁.IsUndefined (.nearest tb₁))
    {x : Dyadic} (hx : x ∈ F₁) (hxnn : 0 ≤ (x : ℝ))
    (hexps : 0 < (x : ℝ) →
      2 * F₁.canonicalExp (Real.sqrt x) ≤ F₁.canonicalExp x ∧
      F₁.canonicalExp (Real.sqrt x) ≤ Int.log 2 (Real.sqrt x) + 1 ∧
      F₂.canonicalExp (Real.sqrt x) + Int.log 2 (Real.sqrt x) + 1
        ≤ 2 * F₁.canonicalExp (Real.sqrt x) - 2)
    {z w : Dyadic}
    (hz : RoundsFinite F₂.unbounded (.nearest tb₂) (Real.sqrt (x : ℝ)) z)
    (hw : RoundsFinite F₁.unbounded (.nearest tb₁) (z : ℝ) w) :
    RoundsFinite F₁.unbounded (.nearest tb₁) (Real.sqrt (x : ℝ)) w := by
  rcases eq_or_lt_of_le hxnn with hx0 | hxpos
  · rw [← hx0, Real.sqrt_zero, show (0 : ℝ) = ((0 : Dyadic) : ℝ) from by simp] at hz ⊢
    exact rndExact (FiniteFormat.zero_mem F₂.unbounded) hz hw
  obtain ⟨c, _, hc⟩ := exists_canonical_rep F₁ hp₁ hx hxpos
  obtain ⟨h1, h2, h3⟩ := hexps hxpos
  exact rndSqrt_core hxpos hundef₁ ⟨c, hc⟩ h1 h2 h3 hz hw
end Mpfx
end

set_option autoImplicit true
open Mpfx
namespace Mpfx
theorem _root_.solution {F₁ F₂ : FiniteFormat} {tb₁ tb₂ : TieBreak} {p₁ p₂ : ℕ}
    {emin₁ emin₂ : ℤ}
    (hp₁ : F₁.p = (p₁ : Prec)) (hp₂ : F₂.p = (p₂ : Prec))
    (hpp : 2 * p₁ + 2 ≤ p₂)
    (hexp₁ : F₁.exp = (emin₁ : QExp)) (hexp₂ : F₂.exp = (emin₂ : QExp))
    (hemin1 : emin₁ ≤ 0)
    (hE : emin₂ ≤ emin₁ - (p₁ : ℤ) - 2 ∨ 2 * emin₂ ≤ emin₁ - 4 * (p₁ : ℤ) - 2)
    (hundef₁ : ¬ F₁.IsUndefined (.nearest tb₁))
    {x : Dyadic} (hx : x ∈ F₁) (hxpos : 0 ≤ (x : ℝ))
    {z w : Dyadic}
    (hz : RoundsFinite F₂.unbounded (.nearest tb₂) (Real.sqrt (x : ℝ)) z)
    (hw : RoundsFinite F₁.unbounded (.nearest tb₁) (z : ℝ) w) :
    RoundsFinite F₁.unbounded (.nearest tb₁) (Real.sqrt (x : ℝ)) w := by
  refine rndSqrt_of hp₁ hundef₁ hx hxpos (fun hxpos => ?_) hz hw
  have hs_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hxpos
  have habs : |Real.sqrt (x : ℝ)| = Real.sqrt (x : ℝ) := abs_of_pos hs_pos
  have hp₁ℤ : (1 : ℤ) ≤ (p₁ : ℤ) := by exact_mod_cast F₁.p_pos hp₁
  have hpp' : 2 * (p₁ : ℤ) + 2 ≤ (p₂ : ℤ) := by omega
  obtain ⟨hloglo, hloghi⟩ := log_sqrt_bounds hxpos
  have hLge : emin₁ ≤ Int.log 2 (x : ℝ) := by
    have := Dyadic.le_log_of_quantum (hexp₁ ▸ hx.2.1) hxpos.ne'
    rwa [abs_of_pos hxpos] at this
  have hcE1s : F₁.canonicalExp (Real.sqrt (x : ℝ))
      = max (Int.log 2 (Real.sqrt (x : ℝ)) + 1 - (p₁ : ℤ)) emin₁ := by
    rw [canonicalExp_expFinite hp₁ hexp₁ (ne_of_gt hs_pos), habs]
  have hcE2s : F₂.canonicalExp (Real.sqrt (x : ℝ))
      = max (Int.log 2 (Real.sqrt (x : ℝ)) + 1 - (p₂ : ℤ)) emin₂ := by
    rw [canonicalExp_expFinite hp₂ hexp₂ (ne_of_gt hs_pos), habs]
  have hcE1x : F₁.canonicalExp (x : ℝ) = max (Int.log 2 (x : ℝ) + 1 - (p₁ : ℤ)) emin₁ := by
    rw [canonicalExp_expFinite hp₁ hexp₁ (ne_of_gt hxpos), abs_of_pos hxpos]
  exact ⟨by rw [hcE1s, hcE1x]; omega, by rw [hcE1s]; omega,
    by rw [hcE1s, hcE2s]; rcases hE with h | h <;> omega⟩
end Mpfx
