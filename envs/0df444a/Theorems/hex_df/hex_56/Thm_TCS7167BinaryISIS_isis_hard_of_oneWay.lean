-- Prove2me | Theorems.hex_df.hex_56.Thm_TCS7167BinaryISIS_isis_hard_of_oneWay
-- name    : TCS7167BinaryISIS.isis_hard_of_oneWay
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T21:56:04.706842+00:00
-- url     : https://prove2.me/theorems/df566254-c439-5cdc-8d57-428ce8ef6134
-- title:
--   One-wayness of the Ajtai candidate gives binary ISIS hardness, given a formatter
-- statement:
--   If the Ajtai knapsack candidate is one way, then average-case binary inhomogeneous SIS is hard — provided there is a polynomial-time way to turn a claimed solution into a full preimage of the challenge.
--
--   The already-published transfer bound goes the other way: it bounds the inversion probability of the candidate by the ISIS success probability, so hardness of ISIS gives one-wayness. This is the converse, and it is what makes the pair an equivalence rather than a one-sided reduction.
--
--   The reduction is unusually clean on the challenge side, because the two games hand out literally the same word: the inverter's challenge is the framed public data, which is exactly the challenge an ISIS solver expects. So the solver needs no translation of its input at all. What it does need is a translation of its *output*: a solver returns a claimed binary vector, while an inverter must return a preimage of the whole challenge, which means re-emitting the public matrix that the challenge already contains, together with the claimed vector in the position the layout assigns it and padding to the original length. That reshaping is the hypothesis `rebuild` here, assumed polynomial time and assumed correct in the one case that matters: when the claimed vector really has the published syndrome, the rebuilt word really is a preimage.
--
--   Everything else is proved. Two facts carry the argument. First, the inverter is a legal adversary: post-processing keeps a sampler fast. Second, the two games are averaged over the same object — the inversion game draws a uniform input, which the layout turns into a uniform matrix and a uniform *planted* vector, while the ISIS game draws a uniform target; the published leftover-hash gap says those two differ by a negligible amount for every sampler whatsoever. Chaining them, a non-negligible ISIS solver yields a non-negligible inverter.
-- source:
--   Derived statement, proved here in the Atlas multi-tape model of Atlas500/GroupB/Models.lean over the binary-ISIS game of TCS7167_BinaryISIS; the converse direction of TCS7167BinaryISIS.inversion_transfer. Cf. M. Ajtai, Generating hard instances of lattice problems, STOC 1996, and O. Goldreich, Foundations of Cryptography I, 2001, Section 2.2, for reductions between one-way functions.

import Definitions.hex_84.hex_c3.Def_TCS7167_BinaryISIS
open Atlas500.B TCS7167BinaryISIS

theorem TCS7167BinaryISIS.isis_hard_of_oneWay (rebuild : Word → Word → Word)
    (hfp : ∃ g, FP g ∧ ∀ c z, g (tuple [c, z]) = rebuild c z)
    (hcorrect : ∀ (N : ℕ) (A : Matrix (level N)) (t : Syndrome (level N)) (z : Word),
      syndrome A (guess N z) = t →
      candidate (rebuild (tuple [unary N, output N A t, []]) z) = output N A t) :
    oneWay false false candidate → ISISHard := by
  sorry
