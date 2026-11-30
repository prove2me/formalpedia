-- Prove2me | Theorems.hex_fa.hex_1e.Thm_P2M_LateralTheory_E_E4_LeafIntBoth_of__318646178caf
-- name    : P2M_LateralTheory_E_E4_LeafIntBoth_of__318646178caf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:13.47486+00:00
-- url     : https://prove2.me/theorems/fa1e94ca-7798-55e4-9400-bf909d8832fa
-- title:
--   P2 M Lateral Theory E E4 Leaf Int Both of  318646178caf: P2 M Lateral Theory E E4 Leaf Int Both of  318646178caf
-- statement:
--   The P2 M Lateral Theory E E4 Leaf Int Both of  318646178caf construction uses the P2 M Lateral Theory E E4 Leaf Int Both of  318646178caf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfF.lean#L47-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfF.lean#L47-L71

import Definitions.hex_31.hex_56.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfE
import Definitions.hex_ff.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial

theorem P2M_LateralTheory_E_E4_LeafIntBoth_of__318646178caf (hM : LeafMinpolyCoeff) : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (t : L),
    Transcendental k t → ∀ x : L,
    IsIntegral (Algebra.adjoin k {t}) x → IsIntegral (Algebra.adjoin k {t⁻¹}) x → IsIntegral k x := by sorry

alias «LateralTheory».«E».«E4».«LeafIntBoth_of'» := P2M_LateralTheory_E_E4_LeafIntBoth_of__318646178caf
