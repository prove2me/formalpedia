-- Prove2me | Theorems.hex_e3.hex_68.Thm_GlobalTheory_CompanionTheory_GLMeasure_sigmaCompact_GL
-- name    : GlobalTheory.CompanionTheory.GLMeasure.sigmaCompact_GL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:44:45.082048+00:00
-- url     : https://prove2.me/theorems/e3681e1f-6d64-5526-9763-9b341b323da0
-- title:
--   GLMeasure: sigma Compact GL
-- statement:
--   The GLMeasure construction uses the sigma Compact GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableT2LocalField.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableT2LocalField.lean#L31-L39

import Mathlib
import Definitions.hex_df.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_TwistClassAssociation_TwClassUnique
import Definitions.hex_d1.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableT2LocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GLMeasure
open ValuativeRel

theorem GlobalTheory.CompanionTheory.GLMeasure.sigmaCompact_GL (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : ℕ) : SigmaCompactSpace (GL (Fin n) k) := by sorry
