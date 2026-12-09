-- Prove2me | Theorems.hex_f1.hex_f9.Thm_PPSLattice_construction46_nonce_abort_negligible
-- name    : PPSLattice.construction46_nonce_abort_negligible
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:54:33.808048+00:00
-- url     : https://prove2.me/theorems/f1f9690e-ddfe-5d25-9f19-15f209a33790
-- title:
--   Negligible adaptive nonce-collision loss for both PPS challenge games
-- statement:
--   Construction 4.6's original fixed-challenge game and its nonce-abort variant have negligible acceptance gap for either hidden bit and either security experiment.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission. Lemmas 4.14 and 4.25 and the shared payload transitions.

import Definitions.hex_42.hex_dc.Def_PPSLattice_GuessAndNonceGames
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Theorems.hex_90.hex_51.Thm_PPSLattice_construction46_guess_abort_bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

theorem construction46_nonce_abort_negligible (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (b : Bool) :
    NoisyOWMPC.Negligible fun lam =>
      |((ppsGuess payload (construction46 P K sC H F G) A lam b) true).toReal -
        ((ppsGuessAbortNonce payload (construction46 P K sC H F G) A lam b) true).toReal| := by sorry

end PPSLattice
