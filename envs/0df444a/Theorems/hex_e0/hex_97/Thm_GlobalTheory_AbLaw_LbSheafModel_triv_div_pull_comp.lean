-- Prove2me | Theorems.hex_e0.hex_97.Thm_GlobalTheory_AbLaw_LbSheafModel_triv_div_pull_comp
-- name    : GlobalTheory.AbLaw.LbSheafModel.triv_div_pull_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:04:21.592755+00:00
-- url     : https://prove2.me/theorems/e097d680-9687-5e86-8923-37ef0d7a7a1e
-- title:
--   Lb Sheaf Model: triv div pull comp
-- statement:
--   The Lb Sheaf Model construction uses the triv div pull comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/NotExistsOfSubsingleton.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/NotExistsOfSubsingleton.lean#L109-L114

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.LbSheafModel
open GlobalTheory.LB
variable {X X' : Scheme.{0}}

theorem GlobalTheory.AbLaw.LbSheafModel.triv_div_pull_comp {X'' : Scheme.{0}} {M : LB X} (hM : M.IsLB) (π : X' ⟶ X)
    (ρ : X'' ⟶ X') : Triv (LB.div ((M.pull π).pull ρ) (M.pull (ρ ≫ π))) := by sorry
