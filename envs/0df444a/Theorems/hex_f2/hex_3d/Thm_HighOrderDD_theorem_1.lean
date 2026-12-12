-- Prove2me | Theorems.hex_f2.hex_3d.Thm_HighOrderDD_theorem_1
-- name    : HighOrderDD.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:25:03.328685+00:00
-- url     : https://prove2.me/theorems/f23d6fb3-75e9-5686-8a39-2a8b4d13df3c
-- title:
--   Theorem 1 (existence of an order-$K$ moment-cancelling sequence with at most $(|G|-1)K$ pulses)
-- statement:
--   Let $\mathcal H_B$ be a complex Hilbert space (possibly infinite-dimensional), $H_{SB}=\sum_{\alpha\neq I}\sigma_\alpha\otimes B_\alpha$ with self-adjoint bounded bath operators $B_\alpha$ on $n$ qubits, $H_0$ an operator on $\mathbb C^{2^n}\otimes\mathcal H_B$, and let $G$ be a decoupling group for $H_0$ and $H_{SB}$ (Eq. (9)). For every integer $K\ge1$ there are $L\le(|G|-1)K$ pulse timings $0<\tau_1<\cdots<\tau_L<1$ and labels $g_0,\dots,g_L\in G$ of the segments $[0,\tau_1),[\tau_1,\tau_2),\dots,[\tau_L,1]$ such that the switching functions $y_\alpha(\tau)=\gamma_\alpha(g_\ell)$ ($\tau$ in segment $\ell$, $g_\ell^\dagger\sigma_\alpha g_\ell=\gamma_\alpha(g_\ell)\sigma_\alpha$), which are constant on each segment and take values $\pm1$, satisfy the order-$K$ moment constraints (Eq. (7))
--   $$M_{\alpha,m}=\int_0^1 y_\alpha(\tau)\tau^m\,d\tau=0,\qquad m=0,\dots,K-1,$$
--   for every Pauli string $\sigma_\alpha$ appearing in $H_{SB}$.
--
--   Differences from the source:
--   - reading: piecewise-constant functions y_α : [0,1] → {±1}, indexed by the Pauli strings in H_SB, constant on the common subintervals → the y_α are the switching functions (Eq. (5)) of one G-labelled partition: y_α(τ) = γ_α(g_ℓ) on segment ℓ, with the same timings and labels for every α; reason: this is the object the proof builds ((S8)-(S13)) and what a pulse sequence is; it implies the printed statement (forget the labelling)
--   - reading: Pauli strings σ_α appearing in H_SB → non-identity strings σ_α with B_α ≠ 0; reason: H_SB = Σ_α σ_α ⊗ B_α over non-identity strings (p. 3); a string with B_α = 0 does not appear
--   - generalization: H_0 = H_S ⊗ I_B + I_S ⊗ H_B with ‖H_0‖ = 1 (p. 3) → H_0 any operator on ℂ^{2^n} ⊗ H_B commuting with every g ⊗ I_B, g ∈ G; reason: the conclusion does not involve H_0; the paper H_0 is an instance (the commutation is part of Eq. (9))
--   - encoding: operators on ℂ^{2^n} ⊗ H_B, σ ⊗ B, g ⊗ I_B → 2^n × 2^n block matrices with bounded operators on H_B as blocks, (σ ⊗ B)_{ij} = σ_{ij} B; reason: M_{2^n}(ℂ) ⊗ B(H_B) ≅ M_{2^n}(B(H_B)); same operators
--   - encoding: G a finite subgroup of the Pauli group P_n → a finite subgroup of the invertible 2^n × 2^n matrices all of whose elements lie in the published pauliGroup (Fin n); reason: P_n consists of invertible matrices; same groups, |G| = Nat.card G
--   - encoding: pulse timings 0 < τ_1 < … < τ_L < 1 and subintervals [0,τ_1), …, [τ_L,1] → τ : Fin L → ℝ strictly increasing in (0,1); segment of t = number of τ_i ≤ t; adjacent segments may share a label; reason: same partition; a repeated label just means no switching at that cut, still within the bound L
-- source:
--   Kim and Marvian, arXiv:2602.05343v2, Theorem 1, p. 3

import Mathlib
import Definitions.hex_90.hex_38.Def_HighOrderDD_SystemBath
import Definitions.hex_a3.hex_56.Def_HighOrderDD_Switching

set_option autoImplicit false

open Matrix QThermalClassical QThermalClassical.Supplement

namespace HighOrderDD

/-- **Theorem 1** (arXiv:2602.05343v2, p. 3). Let `G` be a decoupling group (Eq. (9)) for `H_0` and
`H_SB = Σ_α σ_α ⊗ B_α` on `n` qubits and an arbitrary bath Hilbert space `H_B`. For every
integer `K ≥ 1` there are `L ≤ (|G| - 1) K` interior pulse times `0 < τ_1 < ⋯ < τ_L < 1` and
segment labels `g_0, …, g_L ∈ G` whose switching functions `y_α` (constant on each segment
`[0, τ_1), …, [τ_L, 1]`) satisfy the order-`K` moment constraints `M_{α,m} = 0`, `m < K`
(Eq. (7)), for every Pauli string `σ_α` appearing in `H_SB`. -/
theorem theorem_1 {n : ℕ} {HB : Type*} [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]
    [CompleteSpace HB] (H0 : SBOp n HB) (B : PauliWord (Fin n) → (HB →L[ℂ] HB))
    (hB : ∀ s, IsSelfAdjoint (B s)) (G : Subgroup (Op (Fin n))ˣ)
    (hG : IsDecouplingGroup H0 (interaction B) G) (K : ℕ) (hK : 1 ≤ K) :
    ∃ L : ℕ, L ≤ (Nat.card G - 1) * K ∧ ∃ τ : Fin L → ℝ, IsPulseTimes τ ∧
      ∃ lab : Fin (L + 1) → G, ∀ s : PauliWord (Fin n), Appears B s → ∀ m < K,
        moment (switchingFn τ (fun ℓ => (((lab ℓ : G) : (Op (Fin n))ˣ) : Op (Fin n)))
          (pauliOp s)) m = 0 := by sorry

end HighOrderDD
