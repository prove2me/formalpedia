-- Prove2me | Theorems.hex_f3.hex_84.Thm_PI_UnitaryGroupMassFormula_BetaModX_orth_iff
-- name    : PI.UnitaryGroupMassFormula.BetaModX.orth_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:06:53.394587+00:00
-- url     : https://prove2.me/theorems/f38472b3-849f-5dfc-86f3-4bc6fafef9cb
-- title:
--   Beta Mod X: orth iff
-- statement:
--   The Beta Mod X construction uses the orth iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/MapEqOfIff.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/MapEqOfIff.lean#L27-L37

import Mathlib
import Definitions.hex_ec.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_HQTracePos
import Definitions.hex_93.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_MapEqOfIff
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.UnitaryGroupMassFormula.BetaModX.orth_iff {T' : E} (F' : LFlag S r T') (γ : S.V ≃ₗ[E] S.V) (hiso : ∀ x y, S.hT (γ x) (γ y) = S.hT x y)
    (hX : ∀ v, γ v ∈ Xsp F' ↔ v ∈ Xsp F') (v : S.V) : γ v ∈ Uo F' ↔ v ∈ Uo F' := by sorry
