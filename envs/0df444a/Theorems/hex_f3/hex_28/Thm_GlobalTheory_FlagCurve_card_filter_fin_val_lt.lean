-- Prove2me | Theorems.hex_f3.hex_28.Thm_GlobalTheory_FlagCurve_card_filter_fin_val_lt
-- name    : GlobalTheory.FlagCurve.card_filter_fin_val_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:07:57.689995+00:00
-- url     : https://prove2.me/theorems/f328750e-80ba-40ec-9f36-c376fda86ab0
-- title:
--   Flag Curve: card filter fin val lt
-- statement:
--   The Flag Curve construction uses the card filter fin val lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardCrossingSetEqGrassmannianDim.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardCrossingSetEqGrassmannianDim.lean#L8-L18

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_38.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardCrossingSetEqGrassmannianDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurve

theorem GlobalTheory.FlagCurve.card_filter_fin_val_lt (N j : ℕ) (h : j ≤ N) :
    (Finset.univ.filter fun a : Fin N => (a : ℕ) < j).card = j := by sorry
