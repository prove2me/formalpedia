-- Prove2me | Theorems.hex_e3.hex_0a.Thm_GlobalTheory_K5_lauRed_coeff
-- name    : GlobalTheory.K5.lauRed_coeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:43:21.292864+00:00
-- url     : https://prove2.me/theorems/e30a98ea-1f19-4a8f-9a19-d88d7093e678
-- title:
--   K5: lau Red coeff
-- statement:
--   The K5 construction uses the lau Red coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCompletedLaurentQuotPrimeEquivLaurentFp.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCompletedLaurentQuotPrimeEquivLaurentFp.lean#L14-L15

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_08.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletedLaurentQuotPrimeEquivLaurentFp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5

theorem GlobalTheory.K5.lauRed_coeff (p : ℕ) [Fact p.Prime] (x : Lau p) (n : ℤ) :
    (lauRed p x).coeff n = PadicInt.toZMod (x.coeff n) := by sorry
