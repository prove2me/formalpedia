-- Prove2me | Theorems.hex_e0.hex_59.Thm_UpperTheory_Gal_TranscendenceTraces_trSplitQ_of
-- name    : UpperTheory.Gal.TranscendenceTraces.trSplitQ_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:37:22.358613+00:00
-- url     : https://prove2.me/theorems/e059311f-5104-5148-814d-5a867032762a
-- title:
--   Transcendence Traces: tr Split Q of
-- statement:
--   The Transcendence Traces construction uses the tr Split Q of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PTrSplitQ.lean#L126-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PTrSplitQ.lean#L126-L148

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_95.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PTrSplitQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces

theorem UpperTheory.Gal.TranscendenceTraces.trSplitQ_of :
    TrBCQ → CorrEqQ → TrIdQ → WtLin → WtFlat → MultBasic → TrSplitQ := by sorry
