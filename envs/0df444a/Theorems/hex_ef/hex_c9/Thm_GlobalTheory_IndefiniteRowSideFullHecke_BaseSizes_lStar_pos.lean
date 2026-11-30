-- Prove2me | Theorems.hex_ef.hex_c9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BaseSizes_lStar_pos
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BaseSizes.lStar_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:06:30.126497+00:00
-- url     : https://prove2.me/theorems/efc92f99-ea85-5b3e-b5b1-e06f2e308842
-- title:
--   Base Sizes: l Star pos
-- statement:
--   The Base Sizes construction uses the l Star pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BaseSizes.lean#L123-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BaseSizes.lean#L123-L133

import Mathlib
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open scoped ENNReal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BaseSizes

theorem GlobalTheory.IndefiniteRowSideFullHecke.BaseSizes.lStar_pos {D : D7} (L : SizeData₂ D) : 0 < LevelStarExponents.lStar L := by sorry
