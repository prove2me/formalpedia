-- Prove2me | Theorems.hex_ec.hex_19.Thm_KeychainProblem_matching_auction_exact
-- name    : KeychainProblem.matching_auction_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:53:43.667591+00:00
-- url     : https://prove2.me/theorems/ec1968f9-0d3d-5868-ab35-fc67bf93fa5f
-- title:
--   The antichain auction preserves optimal matching weight
-- statement:
--   The auction constructed from a valid laminar matching instance has normalized, monotone XOS valuations. It satisfies
--   $$
--   \operatorname{OPT}_{\mathrm{auction}}=\operatorname{OPT}_{\mathrm{matching}}.
--   $$
--   Every feasible allocation determines a feasible matching whose weight is its welfare. These identities hold for any explicit oracle answer-length parameter, independently of the oracle implementation.
-- source:
--   Deo-Campo Vuong et al., arXiv:2509.06187v2, Section 3.2, Step 3, pp. 12–14, proof of Lemma 2.

import Definitions.hex_42.hex_a3.Def_KeychainProblem_MatchingAuction
open KeychainProblem KeychainProblem.MatchingAuction

theorem KeychainProblem.matching_auction_exact (J : MWLMInst) (hJ : J.Valid) (B : ℕ) :
    (auction J B).Valid ∧ (auction J B).opt = J.opt ∧
      ∀ a : Fin J.b → Option (Fin J.a), ∃ M, J.IsLaminarMatching M ∧
        (auction J B).welfare a = J.weight M := by sorry
