-- Prove2me | Theorems.hex_e0.hex_8e.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_val_mul_pow
-- name    : Formalism.ExponentWindows.E.PolynomialValuationLemmas.val_mul_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:41:30.638055+00:00
-- url     : https://prove2.me/theorems/e08e651c-f083-4298-8f23-c618a3387898
-- title:
--   Polynomial Valuation Lemmas: val mul pow
-- statement:
--   The Polynomial Valuation Lemmas construction uses the val mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/PolynomialEvaluationValuation.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/PolynomialEvaluationValuation.lean#L45-L48

import Mathlib
import Definitions.hex_1e.hex_fe.Def_Formalism_DistinguishedUnitIdeals_PhiFreeOfBasis
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.PolynomialValuationLemmas

theorem Formalism.ExponentWindows.E.PolynomialValuationLemmas.val_mul_pow (ℓ E : ℕ) [Fact ℓ.Prime] {i : ℤ} (hi : i ≠ 0) :
    padicValInt ℓ (i * ((ℓ ^ E : ℕ) : ℤ)) = E + padicValInt ℓ i := by sorry
