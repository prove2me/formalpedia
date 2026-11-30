-- Prove2me | Theorems.hex_f7.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_Giv_LeadForm_stackedFormEval_eq_ev
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.stackedFormEval_eq_ev
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:20:58.608416+00:00
-- url     : https://prove2.me/theorems/f7722ac8-3ae8-5613-9a41-8dc495785427
-- title:
--   Lead Form: stacked Form Eval eq ev
-- statement:
--   The Lead Form construction uses the stacked Form Eval eq ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalLeadingForm.lean#L125-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalLeadingForm.lean#L125-L130

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_69.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DenominatorOfSpan
import Definitions.hex_29.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraLast
import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalLeadingForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.stackedFormEval_eq_ev {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type}
    [Fintype T] (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F')) :
    stackedFormEval b b' = ev (fun t => ∑ j, C ((b' t : Fin i → K) j) * X j)
      (fun t => ∑ j, C ((b t : Fin i → K) j) * X j) := by sorry
