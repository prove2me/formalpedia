-- Prove2me | Theorems.hex_f4.hex_fe.Thm_DixJac_aeval_padG
-- name    : DixJac.aeval_padG
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:30:38.860192+00:00
-- url     : https://prove2.me/theorems/f4feac23-f3f4-589a-a7c0-8b0ea89d50bd
-- title:
--   Dix Jac: aeval pad G
-- statement:
--   The Dix Jac construction uses the aeval pad G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Pad.lean#L87-L97
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Pad.lean#L87-L97

module
public import Definitions.hex_b1.hex_9a.Def_DixJac_Main
public import Definitions.hex_9a.hex_88.Def_DixJac_Pad
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial JacobianConjecture
open DixJac
variable {K : Type*} [Field K] {n : ℕ}

theorem DixJac.aeval_padG (hn : 3 ≤ n) (q : Fin 3 → K) (u : Fin 3 ⊕ Fin (n - 3)) :
    (padG (K := K) hn).aeval (padPoint hn q) (padEquiv hn u) =
      Sum.elim ((cG (K := K)).aeval q) 0 u := by sorry
