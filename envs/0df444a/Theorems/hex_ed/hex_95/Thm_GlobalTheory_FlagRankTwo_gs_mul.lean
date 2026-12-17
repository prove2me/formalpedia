-- Prove2me | Theorems.hex_ed.hex_95.Thm_GlobalTheory_FlagRankTwo_gs_mul
-- name    : GlobalTheory.FlagRankTwo.gs_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:09:16.138263+00:00
-- url     : https://prove2.me/theorems/ed953938-4db3-5cb1-a8f4-d33a6f74533c
-- title:
--   Flag Rank Two: gs mul
-- statement:
--   The Flag Rank Two construction uses the gs mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairChernExchangeIdentity.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairChernExchangeIdentity.lean#L12-L13

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BracketIndepOfCofactors
import Definitions.hex_16.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairChernExchangeIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV
open GlobalTheory GlobalTheory.FlagRankTwo

theorem GlobalTheory.FlagRankTwo.gs_mul {S : Type*} [CommRing S] (k : ℕ) (x y : S) : gs k x y * (x - y) = x ^ k - y ^ k := by sorry
