-- Prove2me | Theorems.hex_dc.hex_f2.Thm_InfoCausalityTLM_theorem_2
-- name    : InfoCausalityTLM.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:15:04.958503+00:00
-- url     : https://prove2.me/theorems/dcf2f18b-9aed-581a-b6c9-42844beab8dd
-- title:
--   Theorem 2 — generalized information causality is strictly stronger than macroscopic locality in the simplest Bell scenario
-- statement:
--   In the simplest Bell scenario (two binary inputs and two binary outputs per party):
--
--   1. every non-signaling box that satisfies generalized information causality (2), for every input correlation $\varepsilon\in[-1,1]$ and every binary-output channel on Alice's record $(x_0,x_1,a)$ of the parity protocol, is macroscopically local;
--   2. some macroscopically local non-signaling box violates generalized information causality.
--
--   Differences from the source:
--   - reading: "strictly stronger" → clause 1 (inclusion) and clause 2 (strictness); reason: the two clauses are the meaning of "strictly stronger"; the text proves clause 2 and obtains clause 1 from Theorem 1 and [13]
--   - reading: Macroscopic Locality → membership in the first NPA level $Q^1$ (`MacroLocal`); reason: Navascués and Wunderlich [11] proved that the macroscopically local set is $Q^1$
--   - generalization: the generalized information causality principle → its instances for the parity protocol family (`ParityGIC`); reason: in clause 1 this is a weaker hypothesis and in clause 2 a stronger conclusion (a violation of one instance violates the principle), so the Lean statement implies the source's
-- source:
--   Gachechiladze and Miklin, Information Causality Characterizes the Set of Quantum Correlations in the Simplest Bell Scenario, arXiv:2609.10508v1, Theorem 2, p. 3

import Mathlib
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box
import Definitions.hex_ae.hex_e0.Def_InfoCausalityTLM_Protocol
import Definitions.hex_1a.hex_cd.Def_InfoCausalityTLM_MacroLocal

namespace InfoCausalityTLM

/-- Gachechiladze and Miklin, arXiv:2609.10508v1, Theorem 2, p. 3: generalized information
causality is strictly stronger than macroscopic locality in the simplest Bell scenario.
(i) Every binary non-signaling box satisfying generalized IC (2) is macroscopically local;
(ii) some macroscopically local binary non-signaling box violates generalized IC. -/
theorem theorem_2 :
    (∀ P : Behaviour, IsNSBox P → ParityGIC P → MacroLocal P) ∧
    (∃ P : Behaviour, IsNSBox P ∧ MacroLocal P ∧ ¬ ParityGIC P) := by sorry

end InfoCausalityTLM
