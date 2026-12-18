-- Prove2me | Theorems.hex_f0.hex_72.Thm_ThermalMPSChain_lemma_6_6
-- name    : ThermalMPSChain.lemma_6_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:49:06.587183+00:00
-- url     : https://prove2.me/theorems/f072ac8a-afba-5ce7-b95d-f7ecc8cc3eb3
-- title:
--   Lemma 6.6 — X(I + cA)X† pins qubit 1 in the form of Lemma 6.5 (δ = 1/7, decay γ ≤ 1/56)
-- statement:
--   On a chain of $n+1$ qubits, let $A$ be a Pauli string supported in $[a]$, $a\in\{0,\dots,n+1\}$, $c\in[-\delta^a,\delta^a]$ with $\delta=1/7$, and let $X$ be a quasilocal perturbation of the identity with decay $\gamma\le1/56$ (not necessarily Hermitian). Then
--   $$X(I+cA)X^\dagger=\sum_jw_j|s_j\rangle\langle s_j|\otimes(I+c_jB_j)$$
--   with finitely many $w_j\ge0$, single-qubit stabilizer states $|s_j\rangle$, $b_j\in\{1,\dots,n+1\}$, Pauli strings $B_j$ supported in $[2,b_j]$ and reals $|c_j|\le\delta^{b_j-1}$, as in Lemma 6.5.
--
--   Differences from the source:
--   - encoding: a chain of n ≥ 1 qubits → a chain of n + 1 qubits, n ≥ 0; reason: the first qubit is split off (`pinFirst`, `Fin.tail`); same instances
--   - generalization: B_j, c_j, w_j, |s_j⟩ as in Lemma 6.5 (b_j unranged) → b_j ∈ {1, …, n+1}; reason: a stronger conclusion: the proof applies Lemma 6.5 with ℓ, ℓ′ ∈ [n], where b_j ≥ 1 is available (Lemma 6.5's last clause), and Theorem 6.3's iteration needs b_j ≥ 1
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Lemma 6.6, p. 17 (PDF p. 19)

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
set_option autoImplicit false

open scoped BigOperators Matrix Nat

namespace ThermalMPSChain

open Classical

/-- **Lemma 6.6.** arXiv:2602.13386v2, Lemma 6.6, p. 17.

On a chain of `n + 1` qubits, let `A` be a Pauli string supported in `[a]`, `a ∈ {0, …, n+1}`,
`c ∈ [-δ^a, δ^a]` with `δ = 1/7`, and let `X` be a quasilocal perturbation of the identity with
decay `γ ≤ 1/56` (Definition 5.2; `X` is not assumed Hermitian). Then
`X(I + cA)X† = ∑_j w_j |s_j⟩⟨s_j| ⊗ (I + c_j B_j)` with `B_j, c_j, w_j, |s_j⟩` as in Lemma 6.5:
finitely many weights `w_j ≥ 0`, single-qubit stabilizer states `|s_j⟩`, `b_j ∈ {1, …, n+1}`,
Pauli strings `B_j` on qubits `2, …, n+1` supported in `[2, b_j]`, and `|c_j| ≤ δ^{b_j - 1}`. -/
theorem lemma_6_6 (n a : ℕ) (ha : a ≤ n + 1) (A : Fin (n + 1) → Fin 4)
    (hA : PauliSupportedIn A a) (c : ℝ) (hc : |c| ≤ (1 / 7 : ℝ) ^ a) (γ : ℝ)
    (hγ : γ ≤ 1 / 56) (X : Op (n + 1)) (hX : IsQuasilocalPerturbation γ X) :
    ∃ (N : ℕ) (w : Fin N → ℝ) (s : Fin N → Fin 6) (b : Fin N → ℕ) (B : Fin N → Fin n → Fin 4)
      (cj : Fin N → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∀ j, b j ∈ Finset.Icc 1 (n + 1)) ∧
      (∀ j, ∀ i : Fin n, b j ≤ i.val + 1 → B j i = 0) ∧
      (∀ j, |cj j| ≤ (1 / 7 : ℝ) ^ (b j - 1)) ∧
      X * (1 + (c : ℂ) • pauliString A) * Xᴴ =
        ∑ j, (w j : ℂ) • pinFirst (s j) (1 + (cj j : ℂ) • pauliString (B j)) := by sorry

end ThermalMPSChain
