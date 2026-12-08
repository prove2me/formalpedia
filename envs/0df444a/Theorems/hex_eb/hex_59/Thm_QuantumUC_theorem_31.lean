-- Prove2me | Theorems.hex_eb.hex_59.Thm_QuantumUC_theorem_31
-- name    : QuantumUC.theorem_31
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:18.336286+00:00
-- url     : https://prove2.me/theorems/eb595724-e5a1-5987-9060-9afb04dd2d05
-- title:
--   Theorem 31 — no classical PPT protocol in the $F_{COM}$-hybrid model statistically classical-UC-emulates $F_{AND}$ (corrected: footnote-12 interface, honest outputs guaranteed)
-- statement:
--   There is no protocol $\pi$ with parties Alice and Bob in the $F_{COM}$-hybrid model whose machines are classical and whose parties are probabilistic-polynomial-time such that $\pi$ statistically classical-UC-emulates $F_{AND}$ (Definitions 14, 6, 30). $F_{AND}$ has the footnote-12 interface (the adversary learns input and output lengths and schedules the outputs), and when no party is corrupted each party can fetch its output.
--
--   Differences from the source:
--   - encoding: Hilbert spaces C^N with N countable, density operators P(H), superoperators = completely positive trace-preserving maps (p. 10) → operators as coefficient arrays Matrix N N ℂ; densities = published IsDensity; superoperators = published IsTraceClassChannel (linear on trace class, every finite ampliation maps density operators to density operators); reason: same objects: complete positivity is n-positivity for every finite n, and a CPTP map on P(H) extends uniquely to a linear map on trace class; no finite-dimensional cutoff
--   - encoding: network = set of machines with pairwise distinct identities, H_N = H_class ⊗ H_quant ⊗ ⨂_{id ∈ ids_N} H_state_id (p. 11) → Network := Str → Option MachineOp (machine by identity); basis labels of H_N are (class, quant, local state of every identity); reason: identities without a machine are never activated, their registers stay ε, so the execution and Pr[Exec_N(k,z)=1] are the paper's
--   - reading: network execution (p. 11) does not say what happens on an unparsable H_class content or a message to an identity without machine; corruption party (p. 12) on an unparsable content → nobody is activated and the post-step check resets H_class to (ε, environment, ε), H_quant to ε; the corruption party writes ε; reason: the paper's own reset rule for ill-formed messages; these contents never occur in executions of well-formed machines
--   - encoding: keywords are fixed but arbitrary distinct non-empty words; (id_sender, id_rcpt, m) is a bitstring (pp. 9, 11) → keyword n is 1^{n+1}; tuples of bitstrings are encoded by the injective prefix-free code tup (each bit doubled, components terminated by 01); reason: every statement is invariant under renaming the keywords and under changing the injective message encoding
--   - reading: quantum-polynomial-time: a uniform sequence of quantum circuits C_k implements E^(k) (p. 11, footnote 6) → IsQPT: a published poly-time generator writes, on (1^k, 1^L), a circuit over a finite universal gate set (published IsUniversalGateSet) that, with the registers encoded into L+1 qubits each, implements E^(k) on every density operator supported on register contents of length ≤ L; reason: a circuit acts on finitely many qubits while the registers are unbounded; this is polynomial time in k and in the length of the register contents, which makes Adv_dummy (forwarding messages of any length) quantum-polynomial-time as the paper asserts (p. 15)
--   - encoding: machines have superoperators as transition operators; protocols are sets of machines without the identities environment, adversary (pp. 11-12) → MachineOp := ℕ → Superop with the predicate IsMachine (quantified for Adv, Sim, Z) and IsProtocol (a hypothesis on given protocols); reason: Lean keeps the data and the validity conditions separate; the quantifiers range over exactly the machines of the paper
--   - reading: probabilistic-polynomial-time classical machine (Definition 14, not defined in the paper) → IsPPT: the transition is the classical superoperator of the randomized function computed by a polynomial-time Mathlib multi-stack machine (published PolyTimeComputable) from (1^k, state, class, quant, coins) with a polynomial number of uniform coins (polynomial in k plus the register length); reason: the standard notion with the same length convention as IsQPT
--   - correction: Definition 30 (F_AND) as printed: 'sends a · b to Alice and Bob' in one activation → F_AND = ipsFunc {alice, bob} idFAND andCore: the printed core inside the footnote-12 interface (the adversary learns the input/output lengths and delivers each output); when no party is corrupted each party can moreover fetch its output, so the outputs a·b are guaranteed in the honest execution; reason: the model allows one outgoing message per activation (p. 11), so the printed F_AND is not a machine; the footnote-12 interface is the paper's convention for the functionalities of Section 6 (Theorem 31 is the contrast to Theorem 28). With the bare footnote-12 interface the statement is false: the protocol whose parties never act emulates F_AND, the simulator never delivering an output (DISPROOF.md §4). The paper's proof derives 'Alice's and Bob's output is a·b with overwhelming probability' (Lemma 29) from UC security, which needs the outputs to be delivered when nobody is corrupted; guaranteeing them there is the standard non-triviality condition (CLOS02). Excluded cases: the protocols that give no output in honest executions
--   - reading: F_AND is a functionality for Alice and Bob; ρ_F = {P̃ : P ∈ parties_π} ∪ {F} → π.parties = {alice, bob}; reason: with other party sets ρ_F has no dummy for Alice or Bob and the statement degenerates (the empty protocol would emulate F_AND)
--   - generalization: 'classical probabilistic-polynomial-time protocol π' → all machines classical, the parties (not the F_COM instances) probabilistic-polynomial-time; reason: the F_COM instances are fixed machines; no condition is put on them beyond being F_COM, so the class of protocols contains the printed one
--   - reading: dummy-party (Definition 5) on a message that is neither (environment, id_P, m) nor (id_F, id_P, m) → sends nothing (ε); reason: Definition 5 does not cover it; sending nothing returns control to the environment, as in the dummy-adversary's absence
-- source:
--   arXiv:0910.2912v1, Theorem 31, p. 28

import Mathlib
import Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic
import Definitions.hex_5b.hex_db.Def_QuantumUC_Network
import Definitions.hex_83.hex_a5.Def_QuantumUC_Complexity
import Definitions.hex_9f.hex_38.Def_QuantumUC_Security
import Definitions.hex_4f.hex_48.Def_QuantumUC_Program
import Definitions.hex_ad.hex_0d.Def_QuantumUC_Functionalities

set_option autoImplicit false

noncomputable section
open Classical

namespace QuantumUC

/-- arXiv:0910.2912v1, **Theorem 31** (Impossibility of classical multi-party computation), p. 28:
there is no classical probabilistic-polynomial-time protocol `π` (parties Alice and Bob) in the
`F_COM`-hybrid model such that `π` statistically classical-UC-emulates `F_AND` (Definitions 14, 30). -/
theorem theorem_31 :
    ¬ ∃ π : Protocol, IsProtocol π ∧ π.parties = {alice, bob} ∧ InComHybrid π ∧
      IsClassicalProtocol π ∧
      (∀ p ∈ π.parties, ∀ M : MachineOp, π.mach p = some M → IsPPT M) ∧
      StatClassicalUCEmulatesF π FAND := by sorry

end QuantumUC
