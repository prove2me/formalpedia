-- Prove2me | Theorems.hex_f5.hex_37.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_uue_of
-- name    : PI.UnitaryGroupMassFormula.ScalRelRepFree.uue_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:33:05.179691+00:00
-- url     : https://prove2.me/theorems/f537f054-44b8-5bc5-a3cd-b2eaf0ae34b9
-- title:
--   Scal Rel Rep Free: uue of
-- statement:
--   The Scal Rel Rep Free construction uses the uue of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/MapMemSupThree.lean#L278-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/MapMemSupThree.lean#L278-L280

import Mathlib
import Definitions.hex_e4.hex_3d.Def_Formalism_PeriodIntegrals_ScalRelRepFree
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree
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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalRelRepFree
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T₀ T₁ : E} {F : LFlag S r T₀} {F' : LFlag S r T₁}

theorem PI.UnitaryGroupMassFormula.ScalRelRepFree.uue_of {v : S.V} (hv : v ∈ UU Λ F F') : v ∈ UUE Λ F F' := by sorry
