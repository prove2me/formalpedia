-- Prove2me | Theorems.hex_e2.hex_15.Thm_GlobalTheory_CompanionTheory_ShellSum_shell_exponent_identity
-- name    : GlobalTheory.CompanionTheory.ShellSum.shell_exponent_identity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:57.912147+00:00
-- url     : https://prove2.me/theorems/e215da90-2713-5fed-a319-c75a010dcbbc
-- title:
--   Shell Sum: shell exponent identity
-- statement:
--   The Shell Sum construction uses the shell exponent identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaSumMeasureEstimate.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaSumMeasureEstimate.lean#L8-L19

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_a3.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaSumMeasureEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ShellSum

theorem GlobalTheory.CompanionTheory.ShellSum.shell_exponent_identity (q A : ℝ) (L m n : ℤ) (hq : 1 < q) :
    A * q ^ (((n : ℝ) - m) / 4) * q ^ (((m : ℝ) + n) / 2) * q ^ (L - n)
      = A * q ^ L * q ^ ((m : ℝ) / 4) * q ^ (-(n : ℝ) / 4) := by sorry
