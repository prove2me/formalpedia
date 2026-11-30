-- Prove2me | Theorems.hex_dd.hex_0c.Thm_GlobalTheory_MomDict_inOK_iff
-- name    : GlobalTheory.MomDict.inOK_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:59:00.002344+00:00
-- url     : https://prove2.me/theorems/dd0c2d58-2b14-566b-8a52-5ce4713e374d
-- title:
--   Mom Dict: in OK iff
-- statement:
--   The Mom Dict construction uses the in OK iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CmBaseFieldIntegersAndCurveIdealFacts.lean#L46-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CmBaseFieldIntegersAndCurveIdealFacts.lean#L46-L64

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_3d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
open GlobalTheory GlobalTheory.MomDict
open GlobalTheory.MomOne

theorem GlobalTheory.MomDict.inOK_iff (D : D7) (z : ℂ) :
    InOK D.host.d z ↔ ∃ x : 𝓞 D.host.K, z = D.host.φ₀ ((x : D.host.K) : D.host.E) := by sorry
