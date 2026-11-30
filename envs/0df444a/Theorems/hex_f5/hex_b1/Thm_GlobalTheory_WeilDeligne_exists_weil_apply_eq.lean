-- Prove2me | Theorems.hex_f5.hex_b1.Thm_GlobalTheory_WeilDeligne_exists_weil_apply_eq
-- name    : GlobalTheory.WeilDeligne.exists_weil_apply_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:22:06.877136+00:00
-- url     : https://prove2.me/theorems/f5b1bc66-0233-55c3-8dad-c1bd7ad19a90
-- title:
--   Weil Deligne: exists weil apply eq
-- statement:
--   The Weil Deligne construction uses the exists weil apply eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeilGroupAtPlaceDenseInDecompositionGroup.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeilGroupAtPlaceDenseInDecompositionGroup.lean#L10-L17

import Mathlib
import Definitions.hex_5f.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsNotCongPow
import Definitions.hex_9f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionGroupActsResiduesFrobeniusPowerStatement
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFixingActsAsFrobeniusPowerResidueStatement
import Definitions.hex_f3.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupAtPlaceDenseInDecompositionGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.WeilDeligne

theorem GlobalTheory.WeilDeligne.exists_weil_apply_eq : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w),
    ∀ d ∈ Dec (F := E) A, ∀ y : Ω, ∃ τ ∈ Weil h, τ y = d y := by sorry
