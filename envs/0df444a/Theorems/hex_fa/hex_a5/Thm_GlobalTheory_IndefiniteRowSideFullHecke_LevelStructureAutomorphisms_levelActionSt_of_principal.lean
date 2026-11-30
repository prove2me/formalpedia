-- Prove2me | Theorems.hex_fa.hex_a5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelStructureAutomorphisms_levelActionSt_of_principal
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms.levelActionSt_of_principal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:40:31.423232+00:00
-- url     : https://prove2.me/theorems/faa5e006-034f-5104-877e-13342e1e8487
-- title:
--   Level Structure Automorphisms: level Action St of principal
-- statement:
--   The Level Structure Automorphisms construction uses the level Action St of principal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/LevelCarrying.lean#L141-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/LevelCarrying.lean#L141-L142

import Mathlib
import Definitions.hex_71.hex_89.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsCombAt
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_87.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LevelCarrying
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions Formalism.BasicNotions
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms.levelActionSt_of_principal (h : PrincipalLevelAction) (D : D7) : LevelActionSt D := by sorry
