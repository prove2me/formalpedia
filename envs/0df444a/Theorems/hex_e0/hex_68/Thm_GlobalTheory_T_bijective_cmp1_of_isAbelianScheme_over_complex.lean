-- Prove2me | Theorems.hex_e0.hex_68.Thm_GlobalTheory_T_bijective_cmp1_of_isAbelianScheme_over_complex
-- name    : GlobalTheory.T.bijective_cmp1_of_isAbelianScheme_over_complex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:23:05.735484+00:00
-- url     : https://prove2.me/theorems/e068014d-d0be-58af-9891-5580561bf359
-- title:
--   T: bijective cmp1 of is Abelian Scheme over complex
-- statement:
--   The T construction uses the bijective cmp1 of is Abelian Scheme over complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineCechDeRhamComparisonBijectiveComplexAStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineCechDeRhamComparisonBijectiveComplexAStatement.lean#L8-L9

import Mathlib
import Definitions.hex_88.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCechDeRhamComparisonBijectiveComplexA
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_ca.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCechDeRhamComparisonBijectiveComplexAStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bijective_cmp1_of_isAbelianScheme_over_complex : ∀ (A : Over (Sp ℂ)) [GrpObj A], IsAbelianScheme A → Function.Bijective (cmp1 (str A)) := by sorry
