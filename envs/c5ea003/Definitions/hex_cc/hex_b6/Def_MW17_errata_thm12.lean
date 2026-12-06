-- Prove2me | Definitions.hex_cc.hex_b6.Def_MW17_errata_thm12
-- name    : MW17_errata_thm12
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-21T22:26:56.093911+00:00
-- url     : https://prove2.me/theorems/ccb64a79-c548-459c-86f5-08a46a048c99
-- title:
--   Control states of the one-transition machine refuting the printed Theorem 1.2 (Meunier--Woods 2017)
-- statement:
--   This module declares the finite control used in the counterexample to the literal printed Theorem 1.2: an inductive type `Tile.MW17.ErrataProofSteps.FastAccept.State` with two states, `start` and `accept`, together with its decidable equality (derived) and the default state `start` (an `Inhabited` instance, required by the bounded Turing machine interface `MW17.BoundedTM.Machine` of `MW17_shape`).
--
--   It contains no other declaration. The machine built on these states, its transition table and the two-tile simulator family are constructed in the proof of `Tile.MW17.ErrataProofSteps.printed_thm_1_2_false`; only the state type is needed to state that theorem.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Theorem 1.2 (p. 6, repeated p. 42), refuted as printed; tile 142ce52f3, Tile/MW17/Errata/Thm12Printed.lean.

/-!
# Control states of the machine in the printed Theorem 1.2 counterexample (definition only)

The finite control of the one-transition machine that refutes the literal printed Theorem 1.2 of
Meunier and Woods (STOC 2017): a start state and an accepting halt state.  The machine itself, its
transition table and the two-tile simulator family are part of the proof, not of this module.
-/

namespace Tile.MW17.ErrataProofSteps.FastAccept

/-- Start and accepting-halt states of the one-transition machine. -/
inductive State
  | start
  | accept
  deriving DecidableEq

instance : Inhabited State := ⟨.start⟩

end Tile.MW17.ErrataProofSteps.FastAccept


