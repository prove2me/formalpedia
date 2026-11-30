-- Prove2me | Theorems.hex_e9.hex_bd.Thm_PI_UnitaryGroupMassFormula_BetaModX_aut_mul
-- name    : PI.UnitaryGroupMassFormula.BetaModX.aut_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:55:06.896527+00:00
-- url     : https://prove2.me/theorems/e9bd7ea7-74e8-5145-87c4-3d4f20d4bcb1
-- title:
--   Beta Mod X: aut mul
-- statement:
--   The Beta Mod X construction uses the aut mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/Skeleton.lean#L60-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/Skeleton.lean#L60-L75

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.UnitaryGroupMassFormula.BetaModX.aut_mul {Λ : Submodule (𝓞 E) S.V} {β β' : S.V ≃ₗ[E] S.V} (h : IsAutLam S Λ β) (h' : IsAutLam S Λ β') :
    IsAutLam S Λ (β * β') := by sorry
