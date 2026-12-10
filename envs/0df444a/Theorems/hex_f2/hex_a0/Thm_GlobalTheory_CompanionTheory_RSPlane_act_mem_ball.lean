-- Prove2me | Theorems.hex_f2.hex_a0.Thm_GlobalTheory_CompanionTheory_RSPlane_act_mem_ball
-- name    : GlobalTheory.CompanionTheory.RSPlane.act_mem_ball
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T13:53:18.164453+00:00
-- url     : https://prove2.me/theorems/f2a08344-9a8f-568d-897f-47bcc2cdb8b8
-- title:
--   RSPlane: act mem ball
-- statement:
--   The RSPlane construction uses the act mem ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFifthOfSecond.lean#L235-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFifthOfSecond.lean#L235-L243

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompSymm
import Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open ValuativeRel
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]
omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]

theorem GlobalTheory.CompanionTheory.RSPlane.act_mem_ball {r : Fin 2 → F} (hr : r ∈ ball F 0) (κ : integralGL F 2) : act r κ ∈ ball F 0 := by sorry
