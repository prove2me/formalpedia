-- Prove2me | Theorems.hex_e6.hex_83.Thm_GateEffTDHS_eq_63
-- name    : GateEffTDHS.eq_63
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:00:29.08776+00:00
-- url     : https://prove2.me/theorems/e683bc50-e462-5a7f-828e-b76b60117b14
-- title:
--   Eq. (63) — ‖U_H(T) − I‖ ≤ ∫‖H‖ ≤ Λ_h, and the identity circuit in the small-Λ_h regime (§6.1)
-- statement:
--   Let $T\ge0$, let $H:[0,T]\to\mathrm{Herm}(\mathcal H_S)$ be $\beta$-Lipschitz, and let $h:[0,T]\to[0,\infty)$ be $\beta_h$-Lipschitz with $\|H(t)\|\le h(t)$; set $\Lambda_h=\int_0^T h(t)\,dt$. Then
--   $$\|U_H(T)-I\|\le\int_0^T\|H(t)\|\,dt\le\Lambda_h .\qquad(63)$$
--   Consequently, for every $\varepsilon>0$, if $T=0$ or $\Lambda_h\le\varepsilon$, the identity circuit (no gates, no oracle queries, no auxiliary qubits), run with any oracle, satisfies $\|\psi-U_H(T)\psi\|\le\varepsilon$ for every unit state $\psi$.
--
--   Differences from the source:
--   - encoding: H_S, operator norm, the time-ordered propagator U_H → n-qubit coordinates Bits n, opNorm (Euclidean operator norm), the published `propagator` (the solution of i U' = H U, U(0) = I on [0,T], one-sided derivatives at the endpoints; the identity at T = 0); reason: a change of coordinates covering every source instance
--   - reading: the Section 6 hypotheses are stated with T > 0, while the sentence after (63) treats T = 0 → T ≥ 0; reason: the passage explicitly includes T = 0 (where U_H(0) = I and Λ_h = 0)
--   - encoding: the identity circuit gives error at most ε and makes no oracle queries → the empty oracle circuit on the n system wires and 0 auxiliary wires, run with any oracle of any width, has 0 queries and full-output error ≤ ε for every unit input (`Simulates`); reason: the error criterion of Theorems 9 and 14
--   - generalization: ε in the range 0 < ε ≤ 1/2 of Theorem 14 → every ε > 0; reason: the argument does not use ε ≤ 1/2; the Lean statement specializes to the source range
-- source:
--   Chen, Gao, Ji, Li, Wang, Zhou, Gate-Efficient Implementation of the Query-Optimal Time-Dependent Hamiltonian Simulation, arXiv:2608.30629v1, §6.1, Eq. (63), p. 20

import Definitions.hex_f3.hex_7c.Def_TDHamSim_QueryOptimal_Supplement_Reparam

open scoped Matrix.Norms.L2Operator

namespace GateEffTDHS

open TDHamSim.QueryOptimal TDHamSim.QueryOptimal.Supplement

/-- §6.1, Eq. (63), p. 20 (the small-`Λ_h` regime), under the Section 6 hypotheses with
`T ≥ 0`: `H` Hermitian and `β`-Lipschitz on `[0,T]`, `h ≥ 0` and `β_h`-Lipschitz on `[0,T]`,
`‖H(t)‖ ≤ h(t)`, `Λ_h = ∫_0^T h`.
(63): `‖U_H(T) − I‖ ≤ ∫_0^T ‖H(t)‖ dt ≤ Λ_h`.
Consequence: if `T = 0` or `Λ_h ≤ ε`, the identity circuit (no gates, no queries, no auxiliary
wires), run with any oracle, has full-output error at most `ε`. -/
theorem eq_63 {n : ℕ} (H : ℝ → Mat (Bits n)) (h : ℝ → ℝ) (β βh T : ℝ)
    (hT : 0 ≤ T)
    (hHerm : ∀ t ∈ Set.Icc 0 T, (H t).IsHermitian)
    (hHLip : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, opNorm (H t - H s) ≤ β * |t - s|)
    (hh0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ h t)
    (hhLip : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, |h t - h s| ≤ βh * |t - s|)
    (hHh : ∀ t ∈ Set.Icc 0 T, opNorm (H t) ≤ h t) :
    (opNorm (propagator H T T - 1) ≤ ∫ t in (0 : ℝ)..T, opNorm (H t) ∧
      ∫ t in (0 : ℝ)..T, opNorm (H t) ≤ intNorm h T) ∧
    ∀ ε : ℝ, 0 < ε → (T = 0 ∨ intNorm h T ≤ ε) →
      ∀ (w : ℕ) (O : Mat (Bits w)),
        ConstDepthUnitary.OCircuit.queries ([] : ConstDepthUnitary.OCircuit (Wires n 0) w) = 0 ∧
        Simulates ([] : ConstDepthUnitary.OCircuit (Wires n 0) w) O (propagator H T T) ε := by sorry
