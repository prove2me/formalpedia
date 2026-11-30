-- Prove2me | Theorems.hex_f9.hex_7a.Thm_WeylAlgebra_nf_mul_x_sub
-- name    : WeylAlgebra.nf_mul_x_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:11:06.073416+00:00
-- url     : https://prove2.me/theorems/f97ae553-0a89-5cb2-9cb8-2468ca1e3b74
-- title:
--   Weyl Algebra: nf mul x sub
-- statement:
--   The Weyl Algebra construction uses the nf mul x sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L114-L131
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L114-L131

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}

theorem WeylAlgebra.nf_mul_x_sub (i : σ) (P : MvPolynomial σ (MvPolynomial σ R)) :
    nf P * x R i - x R i * nf P = -nf (pderiv i P) := by sorry
