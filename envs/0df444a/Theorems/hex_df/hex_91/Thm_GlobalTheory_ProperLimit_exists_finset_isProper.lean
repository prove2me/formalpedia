-- Prove2me | Theorems.hex_df.hex_91.Thm_GlobalTheory_ProperLimit_exists_finset_isProper
-- name    : GlobalTheory.ProperLimit.exists_finset_isProper
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:26:06.007474+00:00
-- url     : https://prove2.me/theorems/df9151d3-0c52-5594-bd28-cb99319f82b6
-- title:
--   Proper Limit: exists finset is Proper
-- statement:
--   The Proper Limit construction uses the exists finset is Proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversallyClosedOfIsClosedRange.lean#L225-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversallyClosedOfIsClosedRange.lean#L225-L257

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
open GlobalTheory.Spread GlobalTheory.SpreadSep

theorem GlobalTheory.ProperLimit.exists_finset_isProper (k V : Type) [CommRing k] [IsNoetherianRing k] [CommRing V]
    [Algebra k V] {X : Scheme.{0}} (p : X ⟶ Sp k) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    [UniversallyClosed (pullback.snd p (spMap (algebraMap k V)))] :
    ∃ s : Finset V, IsProper (pullback.snd p (spMap (algebraMap k (Algebra.adjoin k (s : Set V))))) := by sorry
