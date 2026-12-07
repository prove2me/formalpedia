-- Prove2me | Theorems.hex_e1.hex_b1.Thm_GlobalTheory_CompanionTheory_WeightRegular_contDiff_entryC
-- name    : GlobalTheory.CompanionTheory.WeightRegular.contDiff_entryC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:12:40.847875+00:00
-- url     : https://prove2.me/theorems/e1b1d984-f1a8-5366-9a9f-46ce90b9ac79
-- title:
--   Weight Regular: cont Diff entry C
-- statement:
--   The Weight Regular construction uses the cont Diff entry C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightRegularity.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightRegularity.lean#L25-L26

import Mathlib
import Definitions.hex_f8.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_StepsD
import Definitions.hex_58.hex_2a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_TrDefs
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_93.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightRegularity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeightRegular

theorem GlobalTheory.CompanionTheory.WeightRegular.contDiff_entryC (i j : Fin 2) : ContDiff ℝ ⊤ (fun h : M22 => ((h i j : ℝ) : ℂ)) := by sorry
