-- Prove2me | Theorems.hex_df.hex_a3.Thm_AtlasBitEncapsulation_fromOneWay
-- name    : AtlasBitEncapsulation.fromOneWay
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-14T05:44:47.385539+00:00
-- url     : https://prove2.me/theorems/dfa33380-6b4f-52a4-a7e7-81ec35a02e2f
-- title:
--   One-bit key encapsulation from uniform one-way functions
-- statement:
--   Assume a polynomial-time function is one-way against uniform probabilistic polynomial-time inversion at the original input length. Construct a one-bit key encapsulation mechanism in the Atlas machine model. The receiver must recover the sender’s local bit except with negligible probability. A uniform efficient observer of the public key and capsule must have negligible advantage in distinguishing the shared bit from an independent fair bit, under either fixed public XOR labeling of the challenge. Key generation and the specified XOR encoding and decoding wrappers must have polynomial-time implementations. This is the open construction obligation in the one-time-pad reduction for TCS-6545.
-- source:
--   TCS-6545, https://vaclavrozhon.github.io/atlas/index.html#TCS-6545. One-bit specialization of Y. Dodis, Introduction to Cryptography, Lecture 6, Definition 5 (Key Encapsulation Mechanism), https://moodle.unige.ch/pluginfile.php/309148/mod_folder/content/0/Introduction%20to%20cryptography%20-%20Dodis.pdf. The OWF-to-encapsulation implication is proposed here as an open subproblem.

import Definitions.hex_82.hex_fc.Def_AtlasBitEncapsulation

theorem AtlasBitEncapsulation.fromOneWay :
    (∃ f, Atlas500.B.oneWay true false f) →
    ∃ m : AtlasBitEncapsulation.Mechanism, AtlasBitEncapsulation.adequate m := by sorry
