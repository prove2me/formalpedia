-- Prove2me | Theorems.hex_fe.hex_72.Thm_GlobalTheory_XiQuotient_isAdicComplete_coker
-- name    : GlobalTheory.XiQuotient.isAdicComplete_coker
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:41:22.80306+00:00
-- url     : https://prove2.me/theorems/fe72097b-b85d-5581-8439-eebf48075ab6
-- title:
--   Xi Quotient: is Adic Complete coker
-- statement:
--   The Xi Quotient construction uses the is Adic Complete coker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TensorQuotientTorsionFreeComplete.lean#L53-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TensorQuotientTorsionFreeComplete.lean#L53-L112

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

theorem GlobalTheory.XiQuotient.isAdicComplete_coker {A Q : Type} [AddCommGroup A] [Module R A] [AddCommGroup Q]
    [Module R Q] (hA : IsAdicComplete (Ideal.span {π}) A) (hπ : ∀ x : A, π • x = 0 → x = 0)
    (f : A →ₗ[R] A) (g : A →ₗ[R] Q) (hg : Function.Surjective g)
    (hfg : ∀ x, g x = 0 ↔ ∃ y, f y = x)
    (hreg : ∀ x y : A, π • x = f y → ∃ y', y = π • y') :
    (∀ q : Q, π • q = 0 → q = 0) ∧ IsAdicComplete (Ideal.span {π}) Q := by sorry
