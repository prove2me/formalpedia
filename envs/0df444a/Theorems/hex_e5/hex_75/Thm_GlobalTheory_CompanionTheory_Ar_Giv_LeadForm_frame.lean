-- Prove2me | Theorems.hex_e5.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Giv_LeadForm_frame
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.frame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:20:57.984871+00:00
-- url     : https://prove2.me/theorems/e57519ca-c29b-59e8-92ef-5e91d179244b
-- title:
--   Lead Form: frame
-- statement:
--   The Lead Form construction uses the frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalLeadingForm.lean#L30-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalLeadingForm.lean#L30-L94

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

theorem GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.frame : ∀ (K : Type) [Field K] [NumberField K] (i : ℕ) (P : Ideal (𝓞 K)), P.IsMaximal → P ≠ ⊥ →
    ∀ L : Submodule (𝓞 K) (Fin i → K), L.FG →
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → Fin i → K) (s : 𝓞 K), s ∉ P ∧ (∀ j, p j ∈ L) ∧
      LinearIndependent K p ∧ ∀ v ∈ L, s • v ∈ Submodule.span (𝓞 K) (Set.range p) := by sorry
