-- Prove2me | Theorems.hex_e5.hex_45.Thm_CumulantFermion_theorem_3_1
-- name    : CumulantFermion.theorem_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:48:00.944849+00:00
-- url     : https://prove2.me/theorems/e545a38c-539c-504a-b093-8f41ae185f6b
-- title:
--   Theorem 3.1 (corrected: truncation error $N\epsilon$) — convergence of the cumulant expansion: $s$-th order $\le N(C\beta M2^{2M}L_gL_V)^s$ and truncation error $\le N\epsilon$
-- statement:
--   There are absolute constants $C,c>0$ such that for every finite mode set $\Omega$ ($N=|\Omega|$), Hermitian $h$, finite family of terms $P$ with $1\le m_P\le M$ and complex coefficients $v_P$, $\beta\ge0$, $L_g$-summable Green's function and $L_V$-summable potential: (i) for every $s\ge1$, $\frac1{s!}\sum_{P_1..P_s\in\mathcal P}|v_{P_1}\cdots v_{P_s}|\int_{[0,\beta]^s}|E_c(\{P_i,\tau_i\}_{i\in[s]})|\,d\tau\le N(C\beta M2^{2M}L_gL_V)^s$; (ii) if moreover $V$ is Hermitian and $C\beta M2^{2M}L_VL_g<0.99$, then for every $\epsilon\in(0,1)$ and every integer $S\ge c(1+\log(1/\epsilon))$, $\big|\log(Z/Z_0)-\sum_{s=1}^S\frac{(-1)^s}{s!}\sum_{P_1..P_s}v_{P_1}\cdots v_{P_s}\int_{[0,\beta]^s}E_c\,d\tau\big|\le N\epsilon$.
--
--   Differences from the source:
--   - correction: truncation error ≤ ϵ → truncation error ≤ N ϵ; reason: false as printed for large N: N/2 decoupled copies of one mode, h = 0, V = Σ_a v ψ_a†ψ_a (M = 1, L_V = 2|v|, L_g = 1/2) give log(Z/Z₀) = N·log((1+e^{−βv})/2) and an S-truncation error N times the one-mode Taylor tail, which exceeds any fixed ϵ for large N; the paper's own target is error Nϵ (pp. 6, 15, 23)
--   - reading: S = Ω(log(1/ϵ)) → ∃ absolute c > 0: every integer S ≥ c(1 + log(1/ϵ)), ϵ ∈ (0,1); reason: Ω(·) hides a universal constant (p. 15)
--   - reading: the Hamiltonian H = H₀ + V (coefficients v_P unrestricted) → clause (ii) assumes V Hermitian; clause (i) holds for complex v_P; reason: log(Z/Z₀) of the Hamiltonian is the real logarithm of a positive ratio
--   - generalization: Ω = Λ × {↑,↓} for a finite lattice Λ ⊂ ℤ^d, N = |Ω| → any finite mode type Ω, N = Fintype.card Ω; reason: the statement uses no lattice structure; Ω = Λ × {↑,↓} is the special case
--   - encoding: fermionic Fock space with CAR operators ψ_a, ψ_a† on Ω → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2, the mode a placed at position Fintype.equivFin Ω a; reason: every ordering of the modes gives a unitarily equivalent CAR representation; traces, Gibbs expectations and Green's functions are unchanged
--   - generalization: M = max_P m_P (Definition 1), the maximal interaction size → M is any upper bound: hypotheses ∀ p, 1 ≤ m_{P_p} and m_{P_p} ≤ M; reason: the bound is stated for every upper bound of the sizes, in particular for the maximum; the standing 1 ≤ m_P is kept
--   - encoding: the list 𝒫 of multi-indices P with coefficients v_P → a finite index type ι with terms P : ι → Term Ω (repeats allowed) and coefficients v : ι → ℂ; P_1..P_s ∈ 𝒫 is p : Fin s → ι; reason: same lists and sums
--   - encoding: time ordering T at equal times (unspecified) → stable sort: equal times keep increasing index order; reason: the equal-time set is a null set in every τ-integral, so integrals do not depend on the rule
--   - encoding: log(Z/Z₀) → Complex.log of the complex ratio partFn/partFn; reason: for Hermitian H the ratio is a positive real, where Complex.log is the real logarithm
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Theorem 3.1, p. 15

import Definitions.hex_78.hex_d0.Def_CumulantFermion_Series

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-- **Theorem 3.1** (convergence of the cumulant expansion), with the truncation error `N ϵ`. There are
absolute constants `C, c > 0` such that for every finite mode set `Ω` (`N = |Ω|`), Hermitian `h`, finite
family of terms with `1 ≤ m_P ≤ M` and complex coefficients, `β ≥ 0`, `L_g`-summable `g` and `L_V`-summable
`V`: (i) for every `s ≥ 1`,
`(1/s!) Σ_{P_1..P_s} |v_{P_1}⋯v_{P_s}| ∫_{[0,β]^s} |E_c({P_i, τ_i})| dτ ≤ N (C β M 2^{2M} L_g L_V)^s`;
(ii) if moreover `V` is Hermitian and `C β M 2^{2M} L_V L_g < 0.99`, then for every `ϵ ∈ (0,1)` and every
`S ≥ c (1 + log(1/ϵ))`,
`|log(Z/Z₀) − Σ_{s=1}^S ((−1)^s/s!) Σ v_{P_1}⋯v_{P_s} ∫_{[0,β]^s} E_c dτ| ≤ N ϵ`.
The printed bound `≤ ϵ` in (ii) is false for large `N` (decoupled copies of one mode)
(arXiv:2512.12010v2, Theorem 3.1, p. 15). -/
theorem theorem_3_1 :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ), h.IsHermitian →
      ∀ {ι : Type} [Fintype ι] (P : ι → Term Ω) (v : ι → ℂ) (M : ℕ),
        (∀ p, 1 ≤ (P p).m) → (∀ p, (P p).m ≤ M) →
      ∀ (β Lg LV : ℝ), 0 ≤ β → IsLgSummable β h Lg → IsLVSummable P v LV →
        (∀ s : ℕ, 1 ≤ s →
          cumulantAbs β h P v s ≤ (Fintype.card Ω : ℝ) * (C * β * M * 2 ^ (2 * M) * Lg * LV) ^ s) ∧
        ((Vop P v).IsHermitian → C * β * M * 2 ^ (2 * M) * LV * Lg < 0.99 →
          ∀ ϵ : ℝ, 0 < ϵ → ϵ < 1 → ∀ S : ℕ, c * (1 + Real.log (1 / ϵ)) ≤ S →
            ‖Complex.log (partFn β (H0op h + Vop P v) / partFn β (H0op h)) -
                ∑ s ∈ Finset.Icc 1 S, cumulantTerm β h P v s‖ ≤ (Fintype.card Ω : ℝ) * ϵ) := by sorry

end CumulantFermion
