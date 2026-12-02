-- Prove2me | Theorems.hex_dd.hex_d9.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uQ_mk
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.uQ_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:28:54.206275+00:00
-- url     : https://prove2.me/theorems/ddd97560-745e-54cb-8a2e-04fb342150c6
-- title:
--   Col: u Q mk
-- statement:
--   The Col construction uses the u Q mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/UQEqZero.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/UQEqZero.lean#L28-L28

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)}

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.uQ_mk (γ : X.L) : uQ X I (Submodule.Quotient.mk γ) = uc (IR I) (γ : Vsp X.dim) := by sorry
