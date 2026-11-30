-- Prove2me | Theorems.hex_e2.hex_35.Thm_Formalism_IrreducibleCountingLemmas_Z_isUnit_sub_of_mem_maximalIdeal
-- name    : Formalism.IrreducibleCountingLemmas.Z.isUnit_sub_of_mem_maximalIdeal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:46:09.985815+00:00
-- url     : https://prove2.me/theorems/e2357b47-dbeb-4fbd-a224-deaa4317b698
-- title:
--   Z: is Unit sub of mem maximal Ideal
-- statement:
--   The Z construction uses the is Unit sub of mem maximal Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/BaseChangeIwahoriFactorization.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/BaseChangeIwahoriFactorization.lean#L7-L9

import Definitions.hex_dd.hex_06.Def_Formalism_PadicSubsetSums_CentralIdempotents_SchurOrthogonalityCompact
import Definitions.hex_85.hex_05.Def_Lemmata_FirstBlockLemmaG_Imports
import Definitions.hex_e9.hex_58.Def_Lemmata_MiscLemmasA_Imports
import Definitions.hex_63.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_BaseChangeIwahoriFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.Z

theorem Formalism.IrreducibleCountingLemmas.Z.isUnit_sub_of_mem_maximalIdeal {O : Type} [CommRing O] [IsLocalRing O] {a m : O}
    (ha : IsUnit a) (hm : m ∈ IsLocalRing.maximalIdeal O) : IsUnit (a - m) := by sorry
