-- Prove2me | solution 1 for Fpy.refine_sound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:42:18.36514+00:00
-- url     : https://prove2.me/submissions/80d491c0-c1a9-42a1-bb5d-40f5f7417528

import Definitions.hex_be.hex_1e.Def_Fpy_FormatInference_Ops
import Definitions.hex_cb.hex_fd.Def_Fpy_FormatInference_Sound
import Definitions.hex_4c.hex_c6.Def_Fpy_FormatInference_Refine
import Theorems.hex_da.hex_93.Thm_Fpy_holds_refine_atom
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
variable {c : Ceiling}
namespace Fpy
theorem _root_.solution {κ : Option Val} {C : Val} (hκ : Admits κ C) :
    ∀ (e : Expr (fpy decode)) {b : Bool} {Γ : AEnv (Fmt.domain c)} {σ : Store},
      Γ.Holds σ → Eval Φ σ C e (.bool b) → (refine κ e b Γ).Holds σ
  | .exact op [e₁], b, Γ, σ, hΓ, h => by
    unfold refine
    split
    · next hop =>
      cases h with
      | exact hl hev =>
        cases hl with
        | @cons _ _ _ _ v₁ _ h₁ hl =>
          cases hl
          change ExactOp.eval op [v₁] = _ at hev
          rw [hop] at hev
          rcases v₁ with _ | _ | _ | _ | _ | _ <;>
            simp only [ExactOp.eval, Option.some.injEq, reduceCtorEq, Val.bool.injEq] at hev
          subst hev
          rw [Bool.not_not]
          exact solution hκ e₁ hΓ h₁
    · exact holds_refine_atom hΓ hκ h
  | .exact op [e₁, e₂], b, Γ, σ, hΓ, h => by
    unfold refine
    split
    · next hop =>
      cases h with
      | exact hl hev =>
        cases hl with
        | @cons _ _ _ _ v₁ _ h₁ hl =>
          cases hl with
          | @cons _ _ _ _ v₂ _ h₂ hl =>
            cases hl
            change ExactOp.eval op [v₁, v₂] = _ at hev
            obtain ⟨rfl, rfl⟩ : v₁ = .bool b ∧ v₂ = .bool b := by
              rcases hop with ⟨hop, rfl⟩ | ⟨hop, rfl⟩ <;> rw [hop] at hev <;>
                rcases v₁ with b₁ | _ | _ | _ | _ | _ <;> rcases v₂ with b₂ | _ | _ | _ | _ | _ <;>
                simp_all [ExactOp.eval, Bool.and_eq_true, Bool.or_eq_false_iff]
            exact solution hκ e₂ (solution hκ e₁ hΓ h₁) h₂
    · exact holds_refine_atom hΓ hκ h
  | .bool _, _, _, _, hΓ, h | .num _, _, _, _, hΓ, h | .var _, _, _, _, hΓ, h
  | .arith _ _, _, _, _, hΓ, h | .list _, _, _, _, hΓ, h | .index _ _, _, _, _, hΓ, h
  | .record _, _, _, _, hΓ, h | .proj _ _, _, _, _, hΓ, h | .call _ _, _, _, _, hΓ, h
  | .real, _, _, _, hΓ, h | .ctx _, _, _, _, hΓ, h
  | .exact _ [], _, _, _, hΓ, h | .exact _ (_ :: _ :: _ :: _), _, _, _, hΓ, h => by
    unfold refine
    exact holds_refine_atom hΓ hκ h
end Fpy
