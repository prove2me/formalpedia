-- Prove2me | Theorems.hex_f7.hex_22.Thm_GlobalTheory_XiCounterexample_conj_emb
-- name    : GlobalTheory.XiCounterexample.conj_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:54:22.853119+00:00
-- url     : https://prove2.me/theorems/f7226327-7c2d-50fa-999a-054da5b9bf9b
-- title:
--   Xi Counterexample: conj emb
-- statement:
--   The Xi Counterexample construction uses the conj emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ExistsXiOKEvenRamified.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ExistsXiOKEvenRamified.lean#L13-L16

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Definitions.hex_dc.hex_ce.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsXiOKEvenRamified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.XiCounterexample
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Theta GlobalTheory.FinalJoin
open GlobalTheory.NormOneChar
open scoped TensorProduct

theorem GlobalTheory.XiCounterexample.conj_emb (D : D7) (φ : D.host.E →+* ℂ) (y : D.host.E) :
    φ (GlobalTheory.Member.cF D y) = starRingEnd ℂ (φ y) := by sorry
