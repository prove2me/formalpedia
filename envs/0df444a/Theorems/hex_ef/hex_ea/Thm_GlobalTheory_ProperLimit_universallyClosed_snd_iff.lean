-- Prove2me | Theorems.hex_ef.hex_ea.Thm_GlobalTheory_ProperLimit_universallyClosed_snd_iff
-- name    : GlobalTheory.ProperLimit.universallyClosed_snd_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:27:08.789133+00:00
-- url     : https://prove2.me/theorems/efea6533-8b50-54b3-95f7-a3dd4595085d
-- title:
--   Proper Limit: universally Closed snd iff
-- statement:
--   The Proper Limit construction uses the universally Closed snd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversallyClosedOfIsClosedRange.lean#L76-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversallyClosedOfIsClosedRange.lean#L76-L103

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

theorem GlobalTheory.ProperLimit.universallyClosed_snd_iff {X Y P S T : Scheme.{0}} {p : X ⟶ S} {π : Y ⟶ X} {q : Y ⟶ P} {t : P ⟶ S}
    [UniversallyClosed π] [Surjective π] [IsProper t] (w : π ≫ p = q ≫ t) (H : ∀ y, GoodAt q y) (g : T ⟶ S) :
    UniversallyClosed (pullback.snd p g) ↔ IsClosed (pullback.fst t g ⁻¹' Set.range q) := by sorry
