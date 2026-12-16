-- Prove2me | Theorems.hex_dc.hex_31.Thm_GlobalTheory_T_siegelTrait_characterGroup_finrank_le_genus_of_three_le
-- name    : GlobalTheory.T.siegelTrait_characterGroup_finrank_le_genus_of_three_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:26:56.373623+00:00
-- url     : https://prove2.me/theorems/dc315016-9dc3-5487-bdc3-d26d9fd8da69
-- title:
--   T: siegel Trait character Group finrank le genus of three le
-- statement:
--   The T construction uses the siegel Trait character Group finrank le genus of three le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelTraitCharacterGroupFinrankLeGenusThreeStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelTraitCharacterGroupFinrankLeGenusThreeStatement.lean#L10-L11

import Mathlib
import Definitions.hex_80.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelTraitCharacterGroupFinrankLeGenusThree
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_c4.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelTraitCharacterGroupFinrankLeGenusThreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegelTrait_characterGroup_finrank_le_genus_of_three_le : ∀ (g n : ℕ) (F : SFam g n (zetaAway n)), 3 ≤ n → ∀ T : Trait F, Module.finrank ℤ T.D.toPre.X ≤ g := by sorry
