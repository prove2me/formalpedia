-- Prove2me | Theorems.hex_f3.hex_9b.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_kapExpWin
-- name    : Formalism.ExponentWindows.E.PolynomialValuationLemmas.kapExpWin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:29:18.902176+00:00
-- url     : https://prove2.me/theorems/f39be79f-01c0-5597-b514-28b725a597e7
-- title:
--   Polynomial Valuation Lemmas: kap Exp Win
-- statement:
--   The Polynomial Valuation Lemmas construction uses the kap Exp Win property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/PolynomialEvaluationValuation.lean#L140-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/PolynomialEvaluationValuation.lean#L140-L158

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

theorem Formalism.ExponentWindows.E.PolynomialValuationLemmas.kapExpWin (ℓ E : ℕ) (JS : Finset ℤ) (K : ℕ) (a : Fin K → ℤ) (y : Fin K → ℕ) (R : ℕ)
    (hp : ℓ.Prime) (h : InWindows JS K a y R) : (kapExp ℓ E JS : ℝ) ≤ kapWin ℓ E K y R := by sorry
