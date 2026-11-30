-- Prove2me | Definitions.hex_f5.hex_f6.Def_Mpfx_Rounding_Special
-- name    : Mpfx_Rounding_Special
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T06:28:33.868177+00:00
-- url     : https://prove2.me/theorems/f5f66b46-f138-45d2-95cc-a5bb528dc3e4
-- title:
--   Special
-- statement:
--   Definitions and structural lemmas for Special, from Brett Saiki and contributors's pinned Correct double rounding and FPy analyses development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bksaiki/mpfx-lean/blob/5085537ae18450579719a16ac4808b20472de1f3/Mpfx/Rounding/Special.lean

import Definitions.hex_62.hex_bf.Def_Mpfx_Rounding_Op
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
import Theorems.hex_b3.hex_c8.Thm_Mpfx_FiniteFormat_neg_mem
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
import Theorems.hex_31.hex_bf.Thm_Mpfx_Format_neg_mem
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
import Theorems.hex_51.hex_97.Thm_Mpfx_RoundsFinite_toNegative_nonneg
import Theorems.hex_72.hex_cf.Thm_Mpfx_Special_neg_neg
import Theorems.hex_58.hex_fb.Thm_Mpfx_WithSpecial_neg_finite
import Theorems.hex_c8.hex_bd.Thm_Mpfx_WithSpecial_neg_neg
import Theorems.hex_4e.hex_9a.Thm_Mpfx_WithSpecial_neg_special
import Theorems.hex_2d.hex_a5.Thm_Mpfx_WithSpecial_toReal_finite
import Theorems.hex_c8.hex_90.Thm_Mpfx_WithSpecial_toReal_special
import Theorems.hex_8f.hex_b1.Thm_Mpfx_boundOK_coe_of_abs_le
import Theorems.hex_b5.hex_b4.Thm_Mpfx_mem_of_mem_unbounded_of_boundOK
import Theorems.hex_8f.hex_a2.Thm_Mpfx_nonneg_coe_real
import Theorems.hex_1a.hex_d4.Thm_Mpfx_not_isUndefined_toNegative
import Theorems.hex_d7.hex_55.Thm_Mpfx_rndUnbounded_satisfies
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
namespace Mpfx
namespace FiniteFormat
noncomputable def maxFinite (F : FiniteFormat) (hb : F.b ≠ ⊤) : Dyadic :=
  rndUnbounded F .toNegative (((F.b.untop hb).val : Dyadic) : ℝ) (not_isUndefined_toNegative F)
theorem maxFinite_spec (F : FiniteFormat) (hb : F.b ≠ ⊤) :
    RoundsFinite F.unbounded .toNegative (((F.b.untop hb).val : Dyadic) : ℝ)
      (F.maxFinite hb) :=
  rndUnbounded_satisfies _ _ _ _
theorem maxFinite_nonneg (F : FiniteFormat) (hb : F.b ≠ ⊤) :
    (0 : ℝ) ≤ (F.maxFinite hb : ℝ) :=
  RoundsFinite.toNegative_nonneg (nonneg_coe_real _) (F.maxFinite_spec hb)
theorem maxFinite_mem (F : FiniteFormat) (hb : F.b ≠ ⊤) : F.maxFinite hb ∈ F := by
  obtain ⟨hmem, hle, -⟩ := F.maxFinite_spec hb
  refine mem_of_mem_unbounded_of_boundOK hmem ?_
  rw [← WithTop.coe_untop F.b hb]
  exact boundOK_coe_of_abs_le (by rw [abs_of_nonneg (F.maxFinite_nonneg hb)]; exact hle)
noncomputable def saturated (F : FiniteFormat) (hb : F.b ≠ ⊤) (negative : Bool) :
    WithSpecial Dyadic :=
  .finite (if negative then -F.maxFinite hb else F.maxFinite hb)
theorem saturated_mem (F : FiniteFormat) (hb : F.b ≠ ⊤) (negative : Bool) :
    F.saturated hb negative ∈ F.values := by
  cases negative
  · exact F.maxFinite_mem hb
  · exact neg_mem (F.maxFinite_mem hb)
end FiniteFormat
namespace SpecialMap
def exact (F : Format) (h : ∀ s, s ∈ F.specials) : SpecialMap F :=
  ⟨.special, h⟩
@[simp] theorem exact_map (F : Format) (h : ∀ s, s ∈ F.specials) (s : Special) :
    (exact F h).map s = .special s := rfl
noncomputable def saturate (F : FiniteFormat) (hb : F.b ≠ ⊤)
    (hnan : Special.nan ∈ F.specials) : SpecialMap F.toFormat where
  map
    | .inf negative => F.saturated hb negative
    | .nan => .special .nan
  mem
    | .inf negative => F.saturated_mem hb negative
    | .nan => hnan
def toNaN (F : Format) (hnan : Special.nan ∈ F.specials) : SpecialMap F :=
  ⟨fun _ => .special .nan, fun _ => hnan⟩
end SpecialMap
namespace OverflowMap
noncomputable def ieee (F : FiniteFormat) (rm : RoundingMode) (hb : F.b ≠ ⊤)
    (hinf : ∀ negative, Special.inf negative ∈ F.specials) : OverflowMap F.toFormat where
  map negative :=
    match rm with
    | .toZero => F.saturated hb negative
    | .toPositive => if negative then F.saturated hb true else .special (.inf false)
    | .toNegative => if negative then .special (.inf true) else F.saturated hb false
    | .awayZero | .toOdd | .nearest _ => .special (.inf negative)
  mem negative := by
    cases rm <;> dsimp only <;> (try split) <;>
      first | exact F.saturated_mem hb _ | exact hinf _
noncomputable def saturate (F : FiniteFormat) (hb : F.b ≠ ⊤) : OverflowMap F.toFormat :=
  ⟨F.saturated hb, F.saturated_mem hb⟩
def toNaN (F : Format) (hnan : Special.nan ∈ F.specials) : OverflowMap F :=
  ⟨fun _ => .special .nan, fun _ => hnan⟩
end OverflowMap
end Mpfx


