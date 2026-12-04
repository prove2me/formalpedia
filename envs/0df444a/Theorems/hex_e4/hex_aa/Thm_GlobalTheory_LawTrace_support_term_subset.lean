-- Prove2me | Theorems.hex_e4.hex_aa.Thm_GlobalTheory_LawTrace_support_term_subset
-- name    : GlobalTheory.LawTrace.support_term_subset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:17:44.737694+00:00
-- url     : https://prove2.me/theorems/e4aabf71-4ad1-5b65-bd32-5c7308add419
-- title:
--   Law Trace: support term subset
-- statement:
--   The Law Trace construction uses the support term subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SupportTermSubset.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SupportTermSubset.lean#L22-L26

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_6d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupportTermSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR
open GlobalTheory GlobalTheory.LawTrace
variable {G Γ W : Type} [Group G] [Group Γ] [AddCommGroup W] [Module ℂ W]
  (ι : Γ →* G) (ρ : Γ →* Module.End ℂ W) (J : Subgroup G) (χ : J →* ℂˣ)
variable {ι ρ J χ}

theorem GlobalTheory.LawTrace.support_term_subset (y x : G) (P : W) :
    Function.support (term ι ρ J χ y x P) ⊆ {γ | (ι γ * y)⁻¹ * x ∈ J} := by sorry
