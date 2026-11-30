-- Prove2me | Theorems.hex_dd.hex_2c.Thm_DualFramesAlt_BlockProductRing_mk_eq_of_mem
-- name    : DualFramesAlt.BlockProductRing.mk_eq_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:16:09.491955+00:00
-- url     : https://prove2.me/theorems/dd2c9d23-9abe-5ba3-a609-4a13631194ed
-- title:
--   Block Product Ring: mk eq of mem
-- statement:
--   The Block Product Ring construction uses the mk eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/BlockProductRing.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/BlockProductRing.lean#L50-L52

import Mathlib
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Definitions.hex_73.hex_5c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_BlockProductRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.BlockProductRing
open PowerSeries

theorem DualFramesAlt.BlockProductRing.mk_eq_of_mem {O : Type*} [CommRing O] {y : O} {F G : PowerSeries O} (h : F - G ∈ DualFramesAlt.eigenRingInvariants.Ia y) :
    Ideal.Quotient.mk (DualFramesAlt.eigenRingInvariants.Ia y) F = Ideal.Quotient.mk (DualFramesAlt.eigenRingInvariants.Ia y) G := by sorry
