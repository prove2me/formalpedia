-- Prove2me | Theorems.hex_fa.hex_70.Thm_DixJac_det_jacobian_padG
-- name    : DixJac.det_jacobian_padG
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:30:40.014321+00:00
-- url     : https://prove2.me/theorems/fa704868-fa28-5b1c-b2dc-7e5c33a4bb6a
-- title:
--   Dix Jac: det jacobian pad G
-- statement:
--   The Dix Jac construction uses the det jacobian pad G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Pad.lean#L54-L81
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Pad.lean#L54-L81

module
public import Definitions.hex_b1.hex_9a.Def_DixJac_Main
public import Definitions.hex_9a.hex_88.Def_DixJac_Pad
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial JacobianConjecture
open DixJac
variable {K : Type*} [Field K] {n : ℕ}

theorem DixJac.det_jacobian_padG (hn : 3 ≤ n) : (padG (K := K) hn).Jacobian.det = 1 := by sorry
