-- Prove2me | Theorems.hex_ff.hex_7a.Thm_FTOneShotEnt_lemma_5_2_4
-- name    : FTOneShotEnt.lemma_5_2_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:46.509949+00:00
-- url     : https://prove2.me/theorems/ff7a847b-7844-5d6c-bbbe-5ebbb6e53adc
-- title:
--   Lemma 5.2.4 — circuit inflation preserves local stochastic Pauli noise
-- statement:
--   For every $m\in\mathbb N$ there are constants $\Lambda,\lambda>0$ such that the following holds. Let $C=C_D\circ\cdots\circ C_1$ be a product of $D$ (nonempty) subcircuits and
--   $$\tilde C(m)=\mathrm{id}^{\circ m}\circ C_D\circ\cdots\circ\mathrm{id}^{\circ m}\circ C_2\circ\mathrm{id}^{\circ m}\circ C_1 .$$
--   Then $\tilde C(m)\gtrsim_{(\Lambda,\lambda)}C$.
--
--   Inserting idle layers (an inflation move) costs only a polynomial change of the noise strength, with constants depending on $m$ alone; the proof gives $2(m+1)^{1/2}p^{1/(2(m+1))}$.
--
--   Differences from the source:
--   - reading: Then C̃(m) ≳ C (constants implicit) → ∃ Λ, λ > 0 depending only on m, before the circuit; reason: the constants are used uniformly over circuit families (Corollary 5.3.6)
--   - encoding: subcircuits C_1, …, C_D → nonempty blocks of consecutive layers of a well-formed circuit; reason: an empty subcircuit is not a subcircuit
--   - encoding: circuits over a valid set of instruments and classically controlled channels (Definitions 2.2.1-2.2.3) → layers of identities, |0⟩-preparations, labelled computational-basis measurements, one-/two-qubit unitaries and classically controlled unitaries on a partition of the qubits; reason: these are the operations of every circuit in the paper (Sections 2.1, 3, 4.1, 5.1); measurement labels keep classical control intact under layer shifts
--   - reading: F ▷◁ C = F' ▷◁ C' (equality of noisy executions) → equality of the CPTP maps on all qubits, measurement record discarded (measured qubits keep |x⟩); reason: the proofs compare circuit actions ignoring the classical outcomes (p. 45) and Definition 4.1.1 compares CPTP maps
--   - encoding: random Pauli fault with Pr[W ⊆ supp F] ≤ p^|W|, p ∈ [0,1] → measurable fault-valued map on a probability space, inequality for every real p, 0 ≤ p ≤ 1 where the strength is quantified; reason: same random variables; for p ≥ 1 the inequality holds for every fault
-- source:
--   arXiv:2604.05870v1, Lemma 5.2.4, p. 48

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves
open MeasureTheory

namespace FTOneShotEnt

/-- Lemma 5.2.4 (arXiv:2604.05870v1, p. 48), circuit inflation: for every `m ∈ ℕ` there are
constants `Λ, λ > 0` such that, whenever `C = C_D ∘ ⋯ ∘ C_1` is a product of subcircuits and
`C̃(m) = id^{∘m} ∘ C_D ∘ ⋯ ∘ id^{∘m} ∘ C_1` (Eq. (5.16)), `C̃(m) ≳_(Λ,λ) C`. -/
theorem lemma_5_2_4 (m : ℕ) :
    ∃ Λ lam : ℝ, 0 < Λ ∧ 0 < lam ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (C C' : Circuit V), C.WellFormed →
        IsInflationMove m C C' → Gtrsim Λ lam C' C := by sorry

end FTOneShotEnt
