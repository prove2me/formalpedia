-- Prove2me | Theorems.hex_ef.hex_41.Thm_GlobalTheory_XiQuotient_isAdicComplete_of_equiv_pi
-- name    : GlobalTheory.XiQuotient.isAdicComplete_of_equiv_pi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:26:24.137687+00:00
-- url     : https://prove2.me/theorems/ef415397-00f5-56ac-aec0-87a02c594cc2
-- title:
--   Xi Quotient: is Adic Complete of equiv pi
-- statement:
--   The Xi Quotient construction uses the is Adic Complete of equiv pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TensorQuotientTorsionFreeComplete.lean#L114-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TensorQuotientTorsionFreeComplete.lean#L114-L138

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.XiQuotient
variable {R : Type} [CommRing R] (π : R)

theorem GlobalTheory.XiQuotient.isAdicComplete_of_equiv_pi {ι Q M : Type} [AddCommGroup Q] [Module R Q] [AddCommGroup M]
    [Module R M] (hQ : IsAdicComplete (Ideal.span {π}) Q) (e : M ≃ₗ[R] (ι → Q)) :
    IsAdicComplete (Ideal.span {π}) M := by sorry
