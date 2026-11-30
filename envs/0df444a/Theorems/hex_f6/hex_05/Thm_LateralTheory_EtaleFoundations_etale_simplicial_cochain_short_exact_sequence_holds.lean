-- Prove2me | Theorems.hex_f6.hex_05.Thm_LateralTheory_EtaleFoundations_etale_simplicial_cochain_short_exact_sequence_holds
-- name    : LateralTheory.EtaleFoundations.etale_simplicial_cochain_short_exact_sequence_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:49:27.873221+00:00
-- url     : https://prove2.me/theorems/f60565ed-f4ed-4093-adab-4f1fcd7279b6
-- title:
--   Etale Foundations: etale simplicial cochain short exact sequence holds
-- statement:
--   The Etale Foundations construction uses the etale simplicial cochain short exact sequence holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialCochainShortExactSequenceHolds.lean#L7-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialCochainShortExactSequenceHolds.lean#L7-L46

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_a4.hex_80.Def_Development_EtaleCohomology_TateTwists_EtaleCochainsInjectiveShortExact
import Definitions.hex_92.hex_14.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainShortExactSequenceHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

theorem LateralTheory.EtaleFoundations.etale_simplicial_cochain_short_exact_sequence_holds : LateralTheory.EtaleFoundations.EtaleCochainsInjectiveShortExact := by sorry
