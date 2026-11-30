-- Prove2me | Theorems.hex_ff.hex_47.Thm_GlobalTheory_MomSetup_embT_Kc
-- name    : GlobalTheory.MomSetup.embT_Kc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:16:54.336279+00:00
-- url     : https://prove2.me/theorems/ff4722c9-5c3d-5994-bdaf-37b96ba90b22
-- title:
--   Mom Setup: emb T Kc
-- statement:
--   The Mom Setup construction uses the emb T Kc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsAnalyticSetupPeriodLatticePair.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsAnalyticSetupPeriodLatticePair.lean#L84-L85

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_3d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFacts
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAnalyticSetupPeriodLatticePair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.MomSetup
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem GlobalTheory.MomSetup.embT_Kc (τ : D.what₂.Tau) (k : D.host.K) : embT D τ (k : D.host.E) = D.host.φ₀ (k : D.host.E) := by sorry
