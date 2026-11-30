-- Prove2me | Theorems.hex_f1.hex_0a.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_Xsp_mem_transport
-- name    : PI.DCRelEquiv.UnitaryGroupMassFormula.Xsp_mem_transport
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:09:54.678078+00:00
-- url     : https://prove2.me/theorems/f10a5999-6f01-4f1b-9ea8-5c3c166a5bc4
-- title:
--   Unitary Group Mass Formula: Xsp mem transport
-- statement:
--   The Unitary Group Mass Formula construction uses the Xsp mem transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelativeEquivalence/DCRelEquivAllHolds.lean#L174-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelativeEquivalence/DCRelEquivAllHolds.lean#L174-L177

import Mathlib
import Definitions.hex_3a.hex_0e.Def_Formalism_PeriodIntegrals_DCRelEquiv
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
variable {Λ : Submodule (𝓞 E) S.V}

theorem PI.DCRelEquiv.UnitaryGroupMassFormula.Xsp_mem_transport {F₁ F₂ : LFlag S r T} {g : S.V ≃ₗ[E] S.V}
    (hfr : ∀ a, frame F₂ a = g (frame F₁ a)) (v : S.V) :
    v ∈ Xsp F₂ ↔ g.symm v ∈ Xsp F₁ := by sorry
