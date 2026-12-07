-- Prove2me | Theorems.hex_e5.hex_95.Thm_GlobalTheory_CompanionTheory_HAbsC_norm_Hw
-- name    : GlobalTheory.CompanionTheory.HAbsC.norm_Hw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:51:19.510354+00:00
-- url     : https://prove2.me/theorems/e595c934-bcb2-549f-b5b0-d01c0b56ced0
-- title:
--   HAbs C: norm Hw
-- statement:
--   The HAbs C construction uses the norm Hw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteHIntegralComplex.lean#L92-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteHIntegralComplex.lean#L92-L101

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_9a.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteHIntegralComplex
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
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HAbsC

theorem GlobalTheory.CompanionTheory.HAbsC.norm_Hw (k : ℕ) (n : ℤ) (s : ℂ) (f : (Fin 2 → ℂ) → ℂ) {v : ℂ} (hv : v ≠ 0) (κ : M22) :
    ‖Hw k n s f v κ‖ = ‖W2 k f (d2 (-v) * (w2 * (Matrix.of κ)⁻¹))‖ * ‖v‖ ^ (-1 - 2 * s.re) := by sorry
