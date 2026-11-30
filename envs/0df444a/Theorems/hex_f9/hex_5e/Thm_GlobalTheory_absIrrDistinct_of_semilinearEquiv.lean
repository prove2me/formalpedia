-- Prove2me | Theorems.hex_f9.hex_5e.Thm_GlobalTheory_absIrrDistinct_of_semilinearEquiv
-- name    : GlobalTheory.absIrrDistinct_of_semilinearEquiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:13:33.751924+00:00
-- url     : https://prove2.me/theorems/f95ee5ae-73ea-4a9c-ba52-62aa9b8adb06
-- title:
--   Global Theory: abs Irr Distinct of semilinear Equiv
-- statement:
--   The Global Theory construction uses the abs Irr Distinct of semilinear Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AbsIrrDistinctMapSurjective.lean#L8-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AbsIrrDistinctMapSurjective.lean#L8-L50

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_09.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AbsIrrDistinctMapSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory

theorem GlobalTheory.absIrrDistinct_of_semilinearEquiv {k L Γ V V' : Type} [Field k] [Field L] [Group Γ]
    [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module L V']
    {σ : k →+* L} {τ : L →+* k} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (ρ : Representation k Γ V) (ρ' : Representation L Γ V') (E : V ≃ₛₗ[σ] V')
    (hE : ∀ g v, E (ρ g v) = ρ' g (E v)) (h : AbsIrrDistinct ρ) : AbsIrrDistinct ρ' := by sorry
