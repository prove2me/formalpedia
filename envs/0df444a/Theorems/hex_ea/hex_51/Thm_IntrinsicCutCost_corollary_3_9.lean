-- Prove2me | Theorems.hex_ea.hex_51.Thm_IntrinsicCutCost_corollary_3_9
-- name    : IntrinsicCutCost.corollary_3_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:17.677963+00:00
-- url     : https://prove2.me/theorems/ea5184ee-ba08-5a47-8647-de2161f2a563
-- title:
--   Corollary 3.9: approximate extraction
-- statement:
--   Let $C$ be a circuit with the resources of Definition 2.2, not required to be exact, whose trajectories implement a trace-preserving instrument on the same data and syndrome output spaces, for a stabilizer code with independent commuting signed generators. Let $F$ be the squared fidelity between the actual and ideal outputs on the reference input $\Phi$ (syndrome register included), $L$ a region, $U=Q\cap L$ and $b_L=|\partial L|$. Then
--
--   1. if $b_L>0$ and $F>0$,
--   $$
--   \operatorname{depth}(C)\ge\frac{\chi_U(S)-\log_2(1/F)}{2b_L};
--   $$
--   2. if $F>0$, the trajectory law on the reference input satisfies
--   $$
--   \Pr_\Phi\big[g_L(\beta)\ge a_F\big]\ge F/2,\qquad a_F=\frac{\chi_U(S)-\log_2(2/F)}{2};
--   $$
--   3. if $b_L=0$, then $F\le2^{-\chi_U(S)}$.
--
--   At fixed positive fidelity, approximation subtracts only a constant from the cut numerator of Theorem 3.5.
--
--   **Formalization Note** Every circuit of the model is a trace-preserving instrument with the syndrome register as classical output, so no separate hypothesis is needed. $\Pr_\Phi$ is the sum of the trajectory probabilities $q_\beta=2^{-n}\||K_\beta\rangle\!\rangle\|^2$ over the trajectories in the event.
--
--   Differences from the source:
--   - generalization: (3.16) under the corollary's hypotheses b_L > 0 and F > 0 → (3.16) under F > 0 alone; reason: when b_L = 0 every g_L(β) is 0 and clause 3 gives F ≤ 2^{−χ}, so a_F < 0 and the event has probability 1; with b_L > 0 the Lean clause is the source's
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Corollary 3.9, eqs. (3.13)-(3.16), p. 19; Appendix A.4, eqs. (A.26)-(A.32), pp. 39-40

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
import Definitions.hex_e7.hex_f0.Def_IntrinsicCutCost_Approx

namespace IntrinsicCutCost

open Matrix

/-- Corollary 3.9 (arXiv:2609.39705v2, p. 19, eqs. (3.15)-(3.16)): approximate extraction.  For
any circuit with the resources of Definition 2.2 (exactness not required; its trajectories form
a trace-preserving instrument with the syndrome register as classical output), with
`F = F((E ⊗ id)(Φ), (M_S ⊗ id)(Φ))` the squared fidelity on the reference input, `U = Q ∩ L` and
`b_L = |∂L|`:
`depth(C) ≥ (χ_U(S) − log₂(1/F))/(2 b_L)` when `b_L > 0` and `F > 0`;
`Pr_Φ[g_L(β) ≥ a_F] ≥ F/2` with `a_F = (χ_U(S) − log₂(2/F))/2` when `F > 0`;
and `F ≤ 2^{−χ_U(S)}` when `b_L = 0`. -/
theorem corollary_3_9 {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (G : SimpleGraph V) (pos : D ↪ V) (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (L : Finset V) :
    let χ : ℝ := chi C.space (dataIn pos L : Set D)
    let F : ℝ := fidelity (approxOut C c) (idealOut C)
    let bL : ℝ := (edgeBoundary G L).card
    (0 < bL → 0 < F → (χ - Real.logb 2 (1 / F)) / (2 * bL) ≤ c.depth) ∧
    (0 < F → F / 2 ≤ ∑ β ∈ Finset.univ.filter
        (fun β => (χ - Real.logb 2 (2 / F)) / 2 ≤ (c.cross L β : ℝ)), trajProb c β) ∧
    (bL = 0 → F ≤ (2 : ℝ) ^ (-χ)) := by sorry

end IntrinsicCutCost
