-- Prove2me | Theorems.hex_e2.hex_db.Thm_ThermalMPSChain_theorem_2_1
-- name    : ThermalMPSChain.theorem_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:54:01.447558+00:00
-- url     : https://prove2.me/theorems/e2dbbd6b-413c-5e09-af22-73c7d91af8f4
-- title:
--   Theorem 2.1 — every 1D Gibbs state is (M₁⋯M_r)σ(M₁⋯M_r)† and a mixture of MPSs of bond dimension ≤ exp(exp(10Kβ̃))
-- statement:
--   Let $H=\sum_{j=1}^{n-K+1}H_j$ be a geometrically $K$-local Hamiltonian on a chain of $n\ge1$ qubits ($K\ge2$, $H_j$ supported on $\{j,\dots,j+K-1\}$, $\|H_j\|\le1$, $H$ Hermitian), let $0\le\beta<\infty$, $\tilde\beta=\max\{1,\beta\}$, $c=10K$, $m_0=\lfloor e^{c\tilde\beta}\rfloor$ and $r=\max(1,n-m_0+1)$. Then:
--
--   (i) (Eq. (3)) there are operators $M_1,\dots,M_r$, each $M_i$ supported between qubits $i$ and $i+m_0-1$, and $\sigma=\sum_{s\in S^n}w_s|s\rangle\langle s|$ with $w_s\ge0$ (separable over stabilizer product states) such that
--   $$g_\beta=(M_1M_2\cdots M_r)\,\sigma\,(M_1M_2\cdots M_r)^\dagger;$$
--
--   (ii) (Eq. (4)) $g_\beta=\sum_{s\in S^n}p_s|\phi_s\rangle\langle\phi_s|$ with $p_s\ge0$, $\sum_sp_s=1$, and every $|\phi_s\rangle$ a matrix product state of bond dimension $D\le\exp(\exp(c\tilde\beta))$.
--
--   Differences from the source:
--   - reading: windows of m = exp(cβ̃) sites (not an integer) and n − m + 1 factors → windows of ⌊exp(10Kβ̃)⌋ sites and n − ⌊exp(10Kβ̃)⌋ + 1 factors; reason: the integer sites of the real interval [i, i + m − 1]; the proof (Theorem 8.1 at β/2, γ = 1/56) gives windows ⌈exp(β̃K(5 + log 56))⌉ ≤ ⌊exp(10Kβ̃)⌋, and the surplus last factors regroup into one window, so this is the strongest reading
--   - reading: n − m + 1 factors (no factor when n < m) → one factor M₁ supported on the whole chain when n < ⌊exp(10Kβ̃)⌋ (r = max(1, n − m₀ + 1)); reason: the proof's last step takes the remaining chain as one block, M_ñ = e^{−βH_[ñ,n]/2}
--   - encoding: matrix product states of bond dimension χ ≤ exp(exp(cβ̃)) → the published IsMPS of uniform (zero-padded) bond dimension D, a natural number with D ≤ exp(exp(10Kβ̃)), normalisation absorbed into the tensors; reason: an MPS of bond dimension at most D is zero-padded to uniform bond dimension D; same states
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Theorem 2.1, p. 3 (PDF p. 5)

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_68.hex_04.Def_ThermalMPSChain_Entanglement
set_option autoImplicit false

open scoped BigOperators Matrix Nat

namespace ThermalMPSChain

open Classical

/-- **Theorem 2.1 (1D thermal states are exact mixtures of MPSs).**
arXiv:2602.13386v2, Theorem 2.1, p. 3.

For every geometrically `K`-local Hamiltonian `H` on a chain of `n ≥ 1` qubits and every inverse
temperature `0 ≤ β < ∞`, with `β̃ = max{1, β}` and `c = 10K`:

(i) (Eq. (3), ladder) with windows of `m₀ = ⌊exp(c β̃)⌋` sites and `r = max(1, n - m₀ + 1)`
factors, there are operators `M_1, …, M_r`, each `M_i` supported between qubits `i` and
`i + m₀ - 1`, and a nonnegative combination `σ` of stabilizer product states such that
`g_β = (M_1 ⋯ M_r) σ (M_1 ⋯ M_r)†`;

(ii) (Eq. (4), mixture) `g_β = ∑_{s ∈ Sⁿ} p_s |ϕ_s⟩⟨ϕ_s|` with `p_s ≥ 0`, `∑_s p_s = 1`, and every
`|ϕ_s⟩` an MPS of bond dimension `D ≤ exp(exp(c β̃))`.

**Formalization Note.** `m = exp(cβ̃)` is not an integer: "supported between qubits `i` and
`i + m − 1`" is read as the integer sites of the real interval `[i, i + m − 1]`, i.e. windows of
`⌊exp(cβ̃)⌋` sites, and there are `n − ⌊exp(cβ̃)⌋ + 1` factors. When `n < ⌊exp(cβ̃)⌋` there is one
factor `M_1` supported on the whole chain. The product `M_1 ⋯ M_r` is
`((List.range' 1 r).map M).prod`. -/
theorem theorem_2_1 (n K : ℕ) (hn : 1 ≤ n) (H : KLocalLine n K) (β : ℝ) (hβ : 0 ≤ β) :
    (∃ M : ℕ → Op n,
        (∀ i ∈ Finset.Icc 1 (max 1 (n + 1 - ⌊Real.exp (10 * (K : ℝ) * betaTilde β)⌋₊)),
          IsSupportedOn (M i) (siteSet n i (i + ⌊Real.exp (10 * (K : ℝ) * betaTilde β)⌋₊ - 1))) ∧
        ∃ σ : Op n, InStabCone σ ∧
          gibbs H β =
            ((List.range' 1 (max 1 (n + 1 - ⌊Real.exp (10 * (K : ℝ) * betaTilde β)⌋₊))).map M).prod *
              σ *
            (((List.range' 1 (max 1 (n + 1 - ⌊Real.exp (10 * (K : ℝ) * betaTilde β)⌋₊))).map M).prod)ᴴ) ∧
    (∃ (p : (Fin n → Fin 6) → ℝ)
        (ϕ : (Fin n → Fin 6) → QuantumFunctionalEstimation.Master.Supplement.UnitVector (Config n))
        (D : ℕ),
        (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧
        (D : ℝ) ≤ Real.exp (Real.exp (10 * (K : ℝ) * betaTilde β)) ∧
        (∀ s, IsQubitMPS D (ϕ s)) ∧
        gibbs H β = ∑ s, (p s : ℂ) • ketbra (ϕ s).val) := by sorry

end ThermalMPSChain
