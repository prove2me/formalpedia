-- Prove2me | Theorems.hex_dd.hex_f9.Thm_GlobalTheory_T_integrable_unit_norm_pow_decay
-- name    : GlobalTheory.T.integrable_unit_norm_pow_decay
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:52:24.298564+00:00
-- url     : https://prove2.me/theorems/ddf9ffb9-9713-51a9-8707-a975c20384ea
-- title:
--   T: integrable unit norm pow decay
-- statement:
--   The T construction uses the integrable unit norm pow decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableUnitNormPowDecayStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableUnitNormPowDecayStatement.lean#L9-L11

import Mathlib
import Definitions.hex_75.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableUnitNormPowDecay
import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_0c.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableUnitNormPowDecayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integrable_unit_norm_pow_decay : ∀ σ : ℝ, 0 < σ → σ < 1 →
    Integrable (fun a : ℂˣ => ‖(a : ℂ)‖ ^ σ * dd a + ‖(a : ℂ)‖ ^ (σ + 1) * dd a) mulC := by sorry
