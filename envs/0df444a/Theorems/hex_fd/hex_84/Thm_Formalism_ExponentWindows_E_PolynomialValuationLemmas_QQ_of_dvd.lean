-- Prove2me | Theorems.hex_fd.hex_84.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_QQ_of_dvd
-- name    : Formalism.ExponentWindows.E.PolynomialValuationLemmas.QQ_of_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:37:34.992425+00:00
-- url     : https://prove2.me/theorems/fd846849-8126-5842-be32-34964c4c8669
-- title:
--   Polynomial Valuation Lemmas: QQ of dvd
-- statement:
--   The Polynomial Valuation Lemmas construction uses the QQ of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/PolynomialEvaluationValuation.lean#L163-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/PolynomialEvaluationValuation.lean#L163-L167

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
variable {O : Type} [CommRing O]

theorem Formalism.ExponentWindows.E.PolynomialValuationLemmas.QQ_of_dvd {l l' : O} (h : l' ∣ l) {x : PowerSeries O} {d : ℕ} (hx : Prim.QQ l x d) :
    Prim.QQ l' x d := by sorry
