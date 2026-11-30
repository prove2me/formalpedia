-- Prove2me | Theorems.hex_fe.hex_4f.Thm_GlobalTheory_HTPair_QuotIsog_s_res_j
-- name    : GlobalTheory.HTPair.QuotIsog.s_res_j
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:26:39.987595+00:00
-- url     : https://prove2.me/theorems/fe4f39df-775d-5f73-aaae-397b49d5c24d
-- title:
--   Quot Isog: s res j
-- statement:
--   The Quot Isog construction uses the s res j property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivSubgroupQuotientTowerRSEqSRes.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivSubgroupQuotientTowerRSEqSRes.lean#L23-L25

import Mathlib
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_39.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivSubgroupQuotientTowerRSEqSRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Coalgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.HTPair
open scoped TensorProduct
open GlobalTheory GlobalTheory.HTPair GlobalTheory.HTPair.QuotIsog
variable {p : ℕ} {O : Type} [CommRing O] {G H : PDivGroup p O} (τ : QuotTower G)

theorem GlobalTheory.HTPair.QuotIsog.s_res_j (m : ℕ) (b : τ.B m) : τ.s m (G.res m (τ.j m b)) = mulBy O _ p b := by sorry
