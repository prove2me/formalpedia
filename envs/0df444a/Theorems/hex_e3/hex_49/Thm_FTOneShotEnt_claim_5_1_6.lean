-- Prove2me | Theorems.hex_e3.hex_49.Thm_FTOneShotEnt_claim_5_1_6
-- name    : FTOneShotEnt.claim_5_1_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:41.608605+00:00
-- url     : https://prove2.me/theorems/e349564d-6b2d-5a45-bfe5-fc5e50d30644
-- title:
--   Claim 5.1.6 (proof of Lemma 5.1.5) — the measurement-flip noise $L$ is local stochastic of strength $(Up)^{1/V}$ (corrected: adaptive-rectangle layer index)
-- statement:
--   Let $C$ be a Clifford circuit, $\mathcal R_1,\dots,\mathcal R_m$ pairwise disjoint adaptive rectangles for $C$, each linear ($P_j(z)=X(A_jz)Z(B_jz)$) and read-once, $U=\max_j|\Omega_1(\mathcal R_j)|$, $V=\max_j|\Omega_2(\mathcal R_j)|$, and $F\sim\mathcal N^{\mathsf P}_C(p)$. For each $j$ let $e_j\in\mathbb F_2^{\Omega_{j,1}}$ mark the measured qubits whose left-boundary error has an $X$ component (Eq. (5.11)), and let $L=\prod_jL_j$ be the stochastic Pauli noise that applies $P_j(e_j)$ on the right boundary of $\mathcal R_j$ (on $\Omega_{j,2}$) and the identity elsewhere. Then
--   $$L\sim\mathcal N^{\mathsf P}_C(p''),\qquad p''=(Up)^{1/V}.$$
--
--   This bounds the errors that a flipped measurement outcome induces through the adaptive correction.
--
--   Differences from the source:
--   - correction: adaptive rectangle: measurement in layer C_t, correction in layer C_{t+1}, wires {t, t+1, t+2} → measurement in the paper's layer t+1, correction and re-preparation in layer t+2; reason: the wires (t, q) are after layer t, and the proof applies F^ℓ before the measurement (p. 45), as in Fig. 20; same reading as the C-rectangle of Lemma 7.1.1
--   - reading: Ω_2 at the measurement layer (not specified in the text) → Ω_2 idles in the measurement layer, and the correction is one classically controlled Pauli on Ω_2; reason: Fig. 20
--   - encoding: U, V := max over rectangles → sup over the family (0 for m = 0); a rectangle starting at the first layer has e_j = 0; reason: no left-boundary wire, no flip
--   - encoding: random Pauli fault with Pr[W ⊆ supp F] ≤ p^|W|, p ∈ [0,1] → measurable fault-valued map on a probability space, inequality for every real p, 0 ≤ p ≤ 1 where the strength is quantified; reason: same random variables; for p ≥ 1 the inequality holds for every fault
--   - encoding: 1-indexed layers and wires → 0-indexed layers and wires (wire w is the paper's wire w+1); reason: relabelling only
-- source:
--   arXiv:2604.05870v1, Claim 5.1.6 (proof of Lemma 5.1.5), p. 46

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves
open MeasureTheory

namespace FTOneShotEnt

/-- Claim 5.1.6 (proof of Lemma 5.1.5, arXiv:2604.05870v1, p. 46): let `C` be a Clifford circuit,
`R_1, …, R_m` pairwise disjoint adaptive rectangles for `C`, each linear and read-once,
`U = max_j |Ω₁(R_j)|`, `V = max_j |Ω₂(R_j)|`, and `F` local stochastic Pauli noise of strength `p`.
Let `L = ∏_j L_j` be the stochastic Pauli noise that applies, on the right boundary of each `R_j`,
the correction `P_j(e_j)` determined by the measurement flips `e_j = e_j(F)` of Eq. (5.11). Then
`L` is local stochastic Pauli noise of strength `p'' = (U p)^{1/V}`. -/
theorem claim_5_1_6 {V : Type*} [Fintype V] [DecidableEq V] (C : Circuit V)
    (hC : C.IsCliffordCircuit) {m : ℕ} (R : Fin m → AdaptiveRect V)
    (hdisj : PairwiseDisjointAdaptiveRects R) (hR : ∀ j, (R j).IsFor C ∧ (R j).IsReadOnce C)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Ω → Fault C.depth V)
    (hF : IsLocalStochastic μ F p) :
    let Umax : ℕ := Finset.univ.sup fun j => (R j).Ω₁.card
    let Vmax : ℕ := Finset.univ.sup fun j => (R j).Ω₂.card
    IsLocalStochastic μ (fun ω => measFlipNoise R (F ω)) (((Umax : ℝ) * p) ^ (1 / (Vmax : ℝ))) := by sorry

end FTOneShotEnt
