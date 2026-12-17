-- Prove2me | Theorems.hex_e1.hex_de.Thm_ChachaPolyCt_Inst_returnSites_lt_of_all
-- name    : ChachaPolyCt.Inst.returnSites_lt_of_all
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:48:20.477471+00:00
-- url     : https://prove2.me/theorems/e1de73fc-21ac-52d1-a20f-5e8bd81556d2
-- title:
--   A bound on all return sites of a function entry from a Boolean check
-- statement:
--   For every function entry `e` and natural number `c`, if `(returnSites e).all (fun r => decide (r.toNat < c)) = true`, then every `r ∈ returnSites e` has `r.toNat < c`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.returnSites_lt_of_all (e : BitVec 64) (c : Nat)
    (h : (returnSites e).all (fun r => decide (r.toNat < c)) = true) :
    ∀ r ∈ returnSites e, r.toNat < c := by sorry
