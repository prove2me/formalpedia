-- Prove2me | Theorems.hex_ed.hex_32.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_decay_of_bounds
-- name    : GlobalTheory.CompanionTheory.GodementFE.Unif.decay_of_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:36.005865+00:00
-- url     : https://prove2.me/theorems/ed322deb-014b-5502-9ab9-a28d6b27dc48
-- title:
--   Unif: decay of bounds
-- statement:
--   The Unif construction uses the decay of bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierBoundSeminorm.lean#L113-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierBoundSeminorm.lean#L113-L166

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE GlobalTheory.CompanionTheory.GodementFE.Unif

theorem GlobalTheory.CompanionTheory.GodementFE.Unif.decay_of_bounds (f : Sp) (C0 C1 C2 : ℝ) (x ξ : ℂ)
    (b0 : ‖sF f x ξ‖ ≤ C0 * dd x)
    (b1 : ‖sF (LineDeriv.lineDerivOp (![0, 1] : Fin 2 → ℂ)
      (LineDeriv.lineDerivOp (![0, 1] : Fin 2 → ℂ) f)) x ξ‖ ≤ C1 * dd x)
    (b2 : ‖sF (LineDeriv.lineDerivOp (![0, Complex.I] : Fin 2 → ℂ)
      (LineDeriv.lineDerivOp (![0, Complex.I] : Fin 2 → ℂ) f)) x ξ‖ ≤ C2 * dd x) :
    ‖sF f x ξ‖ ≤ (C0 + C1 + C2) * (dd x * dd ξ) := by sorry
