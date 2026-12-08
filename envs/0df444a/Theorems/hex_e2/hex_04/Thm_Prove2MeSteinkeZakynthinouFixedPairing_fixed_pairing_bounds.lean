-- Prove2me | Theorems.hex_e2.hex_04.Thm_Prove2MeSteinkeZakynthinouFixedPairing_fixed_pairing_bounds
-- name    : Prove2MeSteinkeZakynthinouFixedPairing.fixed_pairing_bounds
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:58:02.651725+00:00
-- url     : https://prove2.me/theorems/e204f600-9eec-5188-8ece-09aa3ee3de9b
-- title:
--   The same proper learner meets both exact fixed-pool bounds
-- statement:
--   For every nonempty hypothesis name type, every predictor of VC dimension at most d, and 1≤d≤n, a single randomized proper learner achieves mutual information between the uniform selector and whole returned hypothesis at most 19,712d for every fixed paired pool. Every training sample has expected error at most the empirical infimum plus 583√(d/n). [Original source](https://arxiv.org/pdf/2001.09122v3) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinke-zakynthinou-agnostic-vc/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinke-zakynthinou-agnostic-vc/SCOPE.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/AgnosticVC/FixedPairing.lean)
-- source:
--   Steinke–Zakynthinou, survey framework Definition 1.1 and Conjecture 4.18, https://arxiv.org/pdf/2001.09122v3

import Definitions.hex_5f.hex_00.Def_Prove2MeSteinkeZakynthinouFixedPairing

open Prove2MeSteinkeZakynthinouFixedPairing

open scoped BigOperators

theorem Prove2MeSteinkeZakynthinouFixedPairing.fixed_pairing_bounds {X H : Type*} [Nonempty H] (n d : ℕ) (hd : 1 ≤ d) (hn : d ≤ n)
    (predict : H → X → Bool) (hvc : VCBound predict d) :
    ∃ A : Sample n X → PMF H,
      (∀ Z : Pool n X, information A Z ≤ 19712*(d : ℝ)) ∧
      ∀ z : Sample n X,
        (∑' h : H, (A z h).toReal*empiricalError predict z h) ≤
        (⨅ h : H, empiricalError predict z h)+583*Real.sqrt ((d : ℝ)/n) := by sorry
