-- Prove2me | Theorems.hex_e2.hex_47.Thm_P2M_WeylAlgebra_rep___apply_fdd9bafd92c6
-- name    : P2M_WeylAlgebra_rep___apply_fdd9bafd92c6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:56:17.47662+00:00
-- url     : https://prove2.me/theorems/e2471bd9-35b3-5000-a7fa-027f14481de0
-- title:
--   P2 M Weyl Algebra rep   apply fdd9bafd92c6: P2 M Weyl Algebra rep   apply fdd9bafd92c6
-- statement:
--   The P2 M Weyl Algebra rep   apply fdd9bafd92c6 construction uses the P2 M Weyl Algebra rep   apply fdd9bafd92c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L239-L240
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L239-L240

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable (R : Type*) [CommRing R] {σ : Type*}
variable {R}
variable (R σ)
variable {R σ}
variable (R σ)
variable {R σ}

theorem P2M_WeylAlgebra_rep___apply_fdd9bafd92c6 (p q : MvPolynomial σ R) : rep R σ (ι R σ p) q = p * q := by sorry

alias «WeylAlgebra».«rep_ι_apply» := P2M_WeylAlgebra_rep___apply_fdd9bafd92c6
