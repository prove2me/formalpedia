-- Prove2me | Theorems.hex_fc.hex_3d.Thm_GlobalTheory_CompanionTheory_MajC_KernInt_measurable_prof
-- name    : GlobalTheory.CompanionTheory.MajC.KernInt.measurable_prof
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:30:42.051201+00:00
-- url     : https://prove2.me/theorems/fc3d9d19-d31e-5735-a1a4-411a73fe2003
-- title:
--   Kern Int: measurable prof
-- statement:
--   The Kern Int construction uses the measurable prof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelUniformBound.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelUniformBound.lean#L45-L47

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC GlobalTheory.CompanionTheory.MajC.KernInt

theorem GlobalTheory.CompanionTheory.MajC.KernInt.measurable_prof (s T : ℝ) : Measurable (prof s T) := by sorry
