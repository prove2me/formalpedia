-- Prove2me | Theorems.hex_fd.hex_77.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_lpPower_all
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.signedLpSymmetry_lpPower_all
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:06:33.457322+00:00
-- url     : https://prove2.me/theorems/fd77e800-0dcf-4654-98f6-bbabfe059396
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: signed Lp Symmetry lp Power all
-- statement:
--   Every frozen signed `ell_p` symmetry preserves every coordinate `r`-power,
--   not only the physical `p`-power.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryClassification.lean#L201-L233
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryClassification.lean#L201-L233

import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.signedLpSymmetry_lpPower_all {p r : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual)
    (x : Point d) : O3.lpPower r (Q x) = O3.lpPower r x := by sorry
