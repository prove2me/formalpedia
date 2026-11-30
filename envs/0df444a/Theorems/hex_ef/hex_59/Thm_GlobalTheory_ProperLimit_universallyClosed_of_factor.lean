-- Prove2me | Theorems.hex_ef.hex_59.Thm_GlobalTheory_ProperLimit_universallyClosed_of_factor
-- name    : GlobalTheory.ProperLimit.universallyClosed_of_factor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:11:29.057448+00:00
-- url     : https://prove2.me/theorems/ef59679f-cac6-5965-ab12-7f09cd889135
-- title:
--   Proper Limit: universally Closed of factor
-- statement:
--   The Proper Limit construction uses the universally Closed of factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversallyClosedOfIsClosedRange.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversallyClosedOfIsClosedRange.lean#L15-L20

import Mathlib
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparated
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
import Definitions.hex_51.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversallyClosedOfIsClosedRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.ProperLimit

theorem GlobalTheory.ProperLimit.universallyClosed_of_factor {Y P V U V' U' : Scheme.{0}} {q : Y ⟶ P} {v : V ⟶ Y} {r : V ⟶ U}
    {j : U ⟶ P} (h : IsPullback v r q j) [UniversallyClosed r] {v' : V' ⟶ Y} {r' : V' ⟶ U'} (m : U' ⟶ U)
    (h' : IsPullback v' r' q (m ≫ j)) : UniversallyClosed r' := by sorry
