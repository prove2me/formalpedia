-- Prove2me | Theorems.hex_f5.hex_6e.Thm_OrderTrotter_eq63_grouped_evolution_tail
-- name    : OrderTrotter.eq63_grouped_evolution_tail
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:38.785732+00:00
-- url     : https://prove2.me/theorems/f56ecb21-2c66-56b6-b2e4-0b22c9cce6ad
-- title:
--   Grouped evolution-tail bound, Eq. (63): $\|F_{k,q}-F^{[L]}_{k,q}\|\le\int_0^\tau(\tau-s)\|[H_{k-L},e^{isH_{[k-L+1,k-q]}}H_{[k-q+1,k]}e^{-isH_{[k-L+1,k-q]}}]\|ds$
-- statement:
--   For the chain with Hermitian local terms, $1\le q\le L$, $L+1\le k\le n$ and $\tau\ge0$, with $F_{k,q}=U_{k-q}^\dagger U_k$ and $F^{[L]}_{k,q}=e^{iH_{[k-L+1,k-q]}\tau}e^{-iH_{[k-L+1,k]}\tau}$ (Eq. (61)),
--   $$\|F_{k,q}-F^{[L]}_{k,q}\|\le\int_0^\tau(\tau-s)\big\|[H_{k-L},e^{isH_{[k-L+1,k-q]}}H_{[k-q+1,k]}e^{-isH_{[k-L+1,k-q]}}]\big\|\,ds=:\beta^{[L]}_{F,k,q}$$
--   ($H_{[a,b]}=0$ for $a>b$).
--
--   Differences from the source:
--   - generalization: translation-invariant H (H_j = I^{⊗(j−1)} ⊗ h ⊗ I^{⊗(n−j)}, Section II B / Definition 4) → arbitrary Hermitian 2-qubit local terms h_1, …, h_n; reason: the argument uses only locality; the paper says the bound applies to non-translation-invariant H (p. 10); taking h_j = h gives the source statement
--   - encoding: labels k − L, k − q, k − L + 1 as integers → natural-number arithmetic; reason: the hypotheses give q ≤ L < k, so no truncation occurs
--   - encoding: operators on (ℂ²)^{⊗(n+1)} with the spectral norm ‖·‖ → continuous linear endomorphisms of EuclideanSpace ℂ (Fin (n+1) → Fin 2) with the operator norm; H_j = embedding of h_j on qubits j, j+1; H_j := 0 for labels outside 1..n; reason: the operator norm for the Euclidean norm is the spectral norm; same operators
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Grouped evolution-tail bound, Eq. (63), p. 12

import Mathlib
import Definitions.hex_d2.hex_91.Def_OrderTrotter_Commutator
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_4d.hex_0d.Def_OrderTrotter_Increments

set_option autoImplicit false

namespace OrderTrotter

/-- Eq. (63) (arXiv:2610.03672v1, p. 12). For the chain with Hermitian local terms,
`1 ≤ q ≤ L`, `L + 1 ≤ k ≤ n` and `τ ≥ 0`, with `F_{k,q} = U_{k−q}† U_k` and
`F^{[L]}_{k,q} = e^{iH_[k−L+1,k−q]τ} e^{−iH_[k−L+1,k]τ}` (Eq. (61)):
`‖F_{k,q} − F^{[L]}_{k,q}‖ ≤ ∫_0^τ (τ − s) ‖[H_{k−L},
e^{isH_[k−L+1,k−q]} H_[k−q+1,k] e^{−isH_[k−L+1,k−q]}]‖ ds` (`H_[a,b] = 0` for `a > b`). -/
theorem eq63_grouped_evolution_tail (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h)
    (q L k : ℕ) (hq : 1 ≤ q) (hqL : q ≤ L) (hLk : L + 1 ≤ k) (hkn : k ≤ n) (τ : ℝ)
    (hτ : 0 ≤ τ) :
    ‖star (U n h (k - q) τ) * U n h k τ -
        evol (Hsum n h (k - L + 1) (k - q)) (-τ) * evol (Hsum n h (k - L + 1) k) τ‖ ≤
      ∫ s in (0 : ℝ)..τ, (τ - s) *
        ‖comm (term n h (k - L))
          (evol (Hsum n h (k - L + 1) (k - q)) (-s) * Hsum n h (k - q + 1) k *
            evol (Hsum n h (k - L + 1) (k - q)) s)‖ := by sorry

end OrderTrotter
