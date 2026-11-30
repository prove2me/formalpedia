-- Prove2me | Theorems.hex_e6.hex_02.Thm_LateralTheory_E_LeafQuotEtPf_bij
-- name    : LateralTheory.E.LeafQuotEtPf.bij
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:46.365731+00:00
-- url     : https://prove2.me/theorems/e602d9d3-76a8-5c3b-b5f4-6e1f39fb4c46
-- title:
--   Leaf Quot Et Pf: bij
-- statement:
--   The Leaf Quot Et Pf construction uses the bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafQuotEtPf.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafQuotEtPf.lean#L28-L41

import Definitions.hex_ca.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPPf
import Definitions.hex_87.hex_0f.Def_Development_EtaleCohomology_EtaleSheaves_LeafQuotEtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafQuotEtPf

theorem LateralTheory.E.LeafQuotEtPf.bij (d : ℕ) (C : Type) [CommRing C] :
    Function.Bijective ((Ideal.Quotient.mk (J0 d C)).comp MvPolynomial.C) := by sorry
