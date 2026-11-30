-- Prove2me | Theorems.hex_ea.hex_22.Thm_PositivityTheory_RgJS_elementary_relation_of_generating
-- name    : PositivityTheory.RgJS.elementary_relation_of_generating
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:33:50.962191+00:00
-- url     : https://prove2.me/theorems/ea22408f-f9f1-5dc9-a05b-a759246e4932
-- title:
--   Rg JS: elementary relation of generating
-- statement:
--   The Rg JS construction uses the elementary relation of generating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/ProductCoefficients/ElementaryRelationOfGenerating.lean#L111-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/ProductCoefficients/ElementaryRelationOfGenerating.lean#L111-L129

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_6d.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ProductCoefficients_ElementaryRelationOfGenerating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open PositivityTheory PositivityTheory.RgJS
open ElementarySymmetricRelation

theorem PositivityTheory.RgJS.elementary_relation_of_generating : HGen → ERel := by sorry
