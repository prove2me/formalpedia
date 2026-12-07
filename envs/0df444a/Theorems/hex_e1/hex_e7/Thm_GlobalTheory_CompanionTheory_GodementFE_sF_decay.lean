-- Prove2me | Theorems.hex_e1.hex_e7.Thm_GlobalTheory_CompanionTheory_GodementFE_sF_decay
-- name    : GlobalTheory.CompanionTheory.GodementFE.sF_decay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:08:22.806623+00:00
-- url     : https://prove2.me/theorems/e1e71a6a-4d6f-52c4-b1e5-236b4f42389f
-- title:
--   Godement FE: s F decay
-- statement:
--   The Godement FE construction uses the s F decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulCIff.lean#L415-L466
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulCIff.lean#L415-L466

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE

theorem GlobalTheory.CompanionTheory.GodementFE.sF_decay (f : SchwartzMap (Fin 2 → ℂ) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : ℂ, ‖sF f x ξ‖ ≤ C * (dd x * dd ξ) := by sorry
