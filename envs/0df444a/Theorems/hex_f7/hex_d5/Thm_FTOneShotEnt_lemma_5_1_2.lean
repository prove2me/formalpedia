-- Prove2me | Theorems.hex_f7.hex_d5.Thm_FTOneShotEnt_lemma_5_1_2
-- name    : FTOneShotEnt.lemma_5_1_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:37.328196+00:00
-- url     : https://prove2.me/theorems/f7d51b6b-96ee-57fc-b47e-4d46e4416e38
-- title:
--   Lemma 5.1.2 — Pauli error propagation through a Clifford circuit (corrected: strength subscript $p'$)
-- statement:
--   Let $C$ be a depth-$D$ circuit of one- and two-qubit Clifford unitaries on $n$ qubits and $F\sim\mathcal N^{\mathsf P}_C(p)$. Then there is local stochastic Pauli noise $F'\sim\mathcal N^{\mathsf P}_C(p')$ of strength
--   $$p'=D\cdot\Big(2p^{2^{-(D-1)}}\Big)^{1/D}$$
--   such that
--
--   1. $\operatorname{supp}F'\subseteq\{D\}\times[n]$, and
--   2. $F\bowtie C=F'\bowtie C$.
--
--   All Pauli noise of a Clifford circuit can be pushed to its last layer at the price of a weaker, but still local, noise strength.
--
--   Differences from the source:
--   - correction: F′ ∼ N^P_C(p) of strength p′ → F′ local stochastic of strength p′ (Eq. (5.2)); reason: typo: the display (5.2) and the proof's last line give strength p′; with strength p the claim is false (propagation spreads single errors)
--   - encoding: random Pauli fault with Pr[W ⊆ supp F] ≤ p^|W|, p ∈ [0,1] → measurable fault-valued map on a probability space, inequality for every real p, 0 ≤ p ≤ 1 where the strength is quantified; reason: same random variables; for p ≥ 1 the inequality holds for every fault
--   - reading: F ▷◁ C = F' ▷◁ C' (equality of noisy executions) → equality of the CPTP maps on all qubits, measurement record discarded (measured qubits keep |x⟩); reason: the proofs compare circuit actions ignoring the classical outcomes (p. 45) and Definition 4.1.1 compares CPTP maps
--   - encoding: 1-indexed layers and wires → 0-indexed layers and wires (wire w is the paper's wire w+1); reason: relabelling only
-- source:
--   arXiv:2604.05870v1, Lemma 5.1.2, p. 40

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves
open MeasureTheory

namespace FTOneShotEnt

/-- Lemma 5.1.2 (arXiv:2604.05870v1, p. 40), with the strength of `F'` corrected to `p'`: let `C`
be a depth-`D` circuit of one- and two-qubit Clifford unitaries and `F` local stochastic Pauli noise
of strength `p` on `C`. Then there is local stochastic Pauli noise `F'` of strength
`p' = D (2 p^{2^{-(D-1)}})^{1/D}` (Eq. (5.2)) on `C` with (i) `supp F' ⊆ {D} × [n]` and
(ii) `F ▷◁ C = F' ▷◁ C`. -/
theorem lemma_5_1_2 {V : Type*} [Fintype V] [DecidableEq V] (C : Circuit V)
    (hC : C.IsUnitaryClifford) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Ω → Fault C.depth V)
    (hF : IsLocalStochastic μ F p) :
    ∃ F' : Ω → Fault C.depth V,
      IsLocalStochastic μ F'
        (C.depth * (2 * p ^ ((2 : ℝ) ^ (-((C.depth : ℝ) - 1)))) ^ (1 / (C.depth : ℝ))) ∧
      (∀ ω, ∀ w ∈ (F' ω).supp, w.1.val + 1 = C.depth) ∧
      ∀ ω, C.noisyChannel (F ω) = C.noisyChannel (F' ω) := by sorry

end FTOneShotEnt
