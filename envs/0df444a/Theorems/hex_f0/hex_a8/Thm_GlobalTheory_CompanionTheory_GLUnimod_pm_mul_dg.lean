-- Prove2me | Theorems.hex_f0.hex_a8.Thm_GlobalTheory_CompanionTheory_GLUnimod_pm_mul_dg
-- name    : GlobalTheory.CompanionTheory.GLUnimod.pm_mul_dg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:25:59.103537+00:00
-- url     : https://prove2.me/theorems/f0a8845f-be94-5428-ad80-3a2a6f93fd93
-- title:
--   GLUnimod: pm mul dg
-- statement:
--   The GLUnimod construction uses the pm mul dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneralLinearGroupUnimodular.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneralLinearGroupUnimodular.lean#L32-L41

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_57.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralLinearGroupUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GLUnimod
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.GLUnimod.pm_mul_dg (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂˣ) :
    pm σ * dg d = dg (d ∘ σ) * pm σ := by sorry
