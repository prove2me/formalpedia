-- Prove2me | Theorems.hex_e3.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_I2_differentiable_zeroModeLift
-- name    : ReciprocityTheory.ChartRestriction.G.I2.differentiable_zeroModeLift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T11:28:24.549971+00:00
-- url     : https://prove2.me/theorems/e34153db-6ce5-5cf6-862b-a1702c927489
-- title:
--   I2: differentiable zero Mode Lift
-- statement:
--   The I2 construction uses the differentiable zero Mode Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ColAbelC.lean#L214-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ColAbelC.lean#L214-L222

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_a7.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActEMemSpanOmega
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_45.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E}

theorem ReciprocityTheory.ChartRestriction.G.I2.differentiable_zeroModeLift (I : Submodule ℤ (Vsp X.dim)) (q : ℕ) (β : EuclideanSpace ℂ (Fin (Col.gB (IR I))) → ℂ)
    (hβ : Differentiable ℂ β) : Differentiable ℂ (Col.F0 I q β) := by sorry
