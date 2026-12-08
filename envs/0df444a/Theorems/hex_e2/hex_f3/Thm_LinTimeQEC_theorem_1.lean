-- Prove2me | Theorems.hex_e2.hex_f3.Thm_LinTimeQEC_theorem_1
-- name    : LinTimeQEC.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:07.398242+00:00
-- url     : https://prove2.me/theorems/e2f33697-dc1c-5864-b03c-a4f31679a755
-- title:
--   Theorem 1 (p. 2): asymptotically good qubit codes of any rate with linear-size log-depth encoders and linear-time and log-depth O(n log n) decoders
-- statement:
--   For every $R\in(0,1)$ there are $\delta>0$, $C>0$ and a family of qubit CSS codes $Q_k$, each encoded by its CNOT circuit, with strictly increasing block lengths $N_k$, rates $K_k/N_k\to R$ and distance $\ge\delta N_k$, such that for every $k$:
--   - the encoder (and, reversed, the unencoder) has $\le CN_k$ gates and depth $\le C(1+\log N_k)$;
--   - a sequential decoding procedure (unencoding interleaved with unit-cost-RAM classical steps and Pauli corrections) with $\le CN_k$ quantum gates and classical cost $\le CN_k$ returns the message exactly after every Pauli error on at most $\delta N_k$ qubits;
--   - a parallel decoding procedure (Boolean-circuit classical steps) with $\le CN_k$ quantum gates, quantum depth $\le C(1+\log N_k)$, classical depth $\le C(1+\log N_k)$ and $\le CN_k(1+\log N_k)$ classical gates returns the message exactly after every Pauli error on at most $\delta N_k$ qubits.
--
--   Differences from the source:
--   - reading: "an asymptotically good quantum error-correcting code … may be constructed with any rate in (0, 1)" → for each R ∈ (0,1), a family with strictly increasing block lengths N_k, K_k/N_k → R and distance ≥ δN_k, decoded from δN_k Pauli errors by the stated procedures; reason: "asymptotically good" = constant rate and constant relative distance with recovery by the described decoders (pp. 2-3); the rate is exactly R only when n_k/R is integral
--   - reading: Pauli errors on the channel, faultless unencoding and decoding (code-capacity setting, pp. 2, 12, 14; Remark 4.2) → Pauli-frame semantics; a decoding procedure is a hybrid protocol (the encoder reversed, interleaved with X/Z measurements of check qubits, classical computation and Pauli corrections) and "corrects" means zero residual Pauli error on the message qubits after every Pauli error of weight ≤ the bound; reason: error discretisation (p. 12) reduces correction to Pauli errors; the paper’s decoders alternate quantum unencoding and classical error reduction (Remark 4.2)
--   - reading: "decoded using classical circuits with a linear number of gates" → sequential classical steps on a unit-cost RAM with total cost (program lengths + time budgets) ≤ C·N_k; reason: the sequential decoder is the flip algorithm of Section 5.2 run through Lemma 4.1, whose cost argument is a RAM step count ([SS96, Lemma 9]); the paper equates time with number of gates (p. 1)
--   - reading: "logarithmic depth", "O(n log n)", parallel classical algorithm → ≤ C(1 + log N_k) (natural log), ≤ C N_k(1 + log N_k); classical steps are Boolean circuits of fan-in 2 whose depths add up; reason: constants absorb the base of the logarithm and the +1
--   - generalization: encoding and unencoding circuits with a linear number of gates; also parallel encoding and unencoding circuits of logarithmic depth and a linear number of gates → one encoding circuit with both ≤ C·N_k gates and depth ≤ C(1 + log N_k); reason: the single circuit witnesses both clauses (it is the paper’s circuit, Lemma 4.2)
--   - encoding: number of quantum gates; depth → gate counts include single-qubit preparations, measurements and Pauli corrections; depth counts nonempty layers (classical depths of successive classical steps add up); reason: changes linear / logarithmic bounds only by constant factors
-- source:
--   arXiv:2603.04543v2, Theorem 1, p. 2

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
import Definitions.hex_d8.hex_b4.Def_LinTimeQEC_Classical
import Definitions.hex_36.hex_f4.Def_LinTimeQEC_Code
import Definitions.hex_4c.hex_94.Def_LinTimeQEC_Protocol

set_option autoImplicit false

namespace LinTimeQEC

open Filter Topology

/-- **Theorem 1** (arXiv:2603.04543v2, p. 2). For every rate `R ∈ (0, 1)` there is an
asymptotically good family of qubit CSS codes `Q_k` (block lengths `N_k → ∞`, rates
`K_k/N_k → R`, distance `≥ δ N_k`) such that each `Q_k`

* is encoded (and, by the reversed circuit, unencoded) by a CNOT circuit with `≤ C N_k` gates
  and depth `≤ C (1 + log N_k)`;
* has a sequential decoding procedure (unencoding interleaved with classical computation on a
  unit-cost RAM and Pauli corrections) with `≤ C N_k` quantum gates and `≤ C N_k` classical
  cost, returning the message exactly after every Pauli error on at most `δ N_k` qubits;
* has a parallel decoding procedure (classical steps Boolean circuits of fan-in two) of
  quantum and classical depth `≤ C (1 + log N_k)`, with `≤ C N_k` quantum gates and
  `≤ C N_k (1 + log N_k)` classical gates, returning the message exactly after every Pauli
  error on at most `δ N_k` qubits;

with one `δ > 0` and one `C` for the whole family. -/
theorem theorem_1 (R : ℝ) (hR0 : 0 < R) (hR1 : R < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ Q : ℕ → EncodedCode,
      ∃ seqDec : (k : ℕ) → Protocol (Q k).N RAMModel.Prog,
      ∃ parDec : (k : ℕ) → Protocol (Q k).N BoolModel.Prog,
        StrictMono (fun k => (Q k).N) ∧
        Tendsto (fun k => ((Q k).K : ℝ) / (Q k).N) atTop (𝓝 R) ∧
        ∀ k,
          (Q k).Encodes ∧
          ((Q k).encGates : ℝ) ≤ C * (Q k).N ∧
          ((Q k).encDepth : ℝ) ≤ C * (1 + Real.log (Q k).N) ∧
          (Q k).DistanceAtLeast (δ * (Q k).N) ∧
          CorrectsUpTo RAMModel (Q k) (seqDec k) (δ * (Q k).N) ∧
          ((seqDec k).qGates : ℝ) ≤ C * (Q k).N ∧
          (Protocol.seqCost (seqDec k) : ℝ) ≤ C * (Q k).N ∧
          CorrectsUpTo BoolModel (Q k) (parDec k) (δ * (Q k).N) ∧
          ((parDec k).qGates : ℝ) ≤ C * (Q k).N ∧
          ((parDec k).qDepth : ℝ) ≤ C * (1 + Real.log (Q k).N) ∧
          (Protocol.boolDepth (parDec k) : ℝ) ≤ C * (1 + Real.log (Q k).N) ∧
          (Protocol.boolSize (parDec k) : ℝ) ≤ C * (Q k).N * (1 + Real.log (Q k).N) := by sorry

end LinTimeQEC
