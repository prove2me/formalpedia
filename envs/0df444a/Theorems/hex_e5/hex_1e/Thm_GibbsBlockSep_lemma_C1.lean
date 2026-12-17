-- Prove2me | Theorems.hex_e5.hex_1e.Thm_GibbsBlockSep_lemma_C1
-- name    : GibbsBlockSep.lemma_C1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:47.412165+00:00
-- url     : https://prove2.me/theorems/e51e7381-af83-5dc6-adcb-ac473b6a877d
-- title:
--   Lemma C1 — pinning the first $k$ sites: $1+cP=\sum_\sigma\omega^{(\sigma)}_{[1,k]}\otimes(1+c'_\sigma P_{[k+1,n]})$, $\omega^{(\sigma)}\succeq2^{-k}(1-\lambda)^{q_k}\mathbb 1$
-- statement:
--   Let $-1\le c\le1$, let $n>k$ be natural numbers, let $P=P_1\otimes\cdots\otimes P_n$ be a Pauli string on an open chain of $n$ qubits with Pauli weight $q_k$ on $[k]$, and let $0<\lambda<1$. Then
--   $$\mathbb 1+cP=\sum_{\sigma_1,\dots,\sigma_k=\pm1}\omega^{(\sigma)}_{[1,k]}\otimes\big(\mathbb 1+c'_\sigma P_{[k+1,n]}\big),\qquad c'_\sigma=c\Big(\prod_{j\le k:P_j\ne\mathbb 1}\sigma_j\Big)\lambda^{-q_k},$$
--   where every $\omega^{(\sigma)}_{[1,k]}$ is a product state on the first $k$ qubits (a tensor product of single-qubit density matrices) with $\omega^{(\sigma)}_{[1,k]}\succeq2^{-k}(1-\lambda)^{q_k}\mathbb 1$.
--
--   Differences from the source:
--   - encoding: σ ∈ {±1}^k; ω ⊗ (1 + c′P_{[k+1,n]}); ω ⪰ η1 on the first k qubits → σ : Fin k → Bool with sign pm; the product (ω ⊗ 1)(1 + c′ 1_{[1,k]} ⊗ P_{[k+1,n]}) of operators on the whole chain; ω ⊗ 1 ⪰ η1 on the chain; reason: Lean convention; ω ⊗ 1 ⪰ η1 iff ω ⪰ η1, and the product of operators on disjoint sites is their tensor product
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, Lemma C1, p. 10

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
import Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring
import Definitions.hex_2a.hex_ca.Def_GibbsBlockSep_Pinning

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace GibbsBlockSep

open Classical
open ThermalMPSChain

/-- Lemma C1 (arXiv:2609.35973v1, p. 10). On an open chain of `n` qubits, for `-1 ≤ c ≤ 1`, `k < n`,
a Pauli string `P` with Pauli weight `q_k` on `[k]` and `0 < λ < 1`:
`1 + cP = ∑_{σ ∈ {±1}^k} ω^{(σ)}_{[1,k]} ⊗ (1 + c'_σ P_{[k+1,n]})` with
`c'_σ = c (∏_{j ≤ k, P_j ≠ 1} σ_j) λ^{-q_k}` and `ω^{(σ)}` a product state with
`ω^{(σ)} ⪰ 2^{-k}(1-λ)^{q_k} 1`. -/
theorem lemma_C1 (n k : ℕ) (hk : k < n) (c : ℝ) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) (p : Fin n → Fin 4) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ τ : (Fin k → Bool) → Fin n → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ σ, ∀ i : Fin n, i.val < k → IsQubitState (τ σ i)) ∧
      (∀ σ, LoewnerLE ((((1 / 2 : ℝ) ^ k * (1 - lam) ^ pauliWeightPrefix p k : ℝ) : ℂ) • (1 : Op n))
        (pinnedProd k (τ σ))) ∧
      (1 : Op n) + ((c : ℝ) : ℂ) • pauliString p =
        ∑ σ : Fin k → Bool, pinnedProd k (τ σ) *
          ((1 : Op n) + (((c * (∏ i : Fin k, if p (Fin.castLE hk.le i) ≠ 0 then pm (σ i) else 1) *
              lam ^ (-(pauliWeightPrefix p k : ℤ)) : ℝ)) : ℂ) • pauliString (tailLabels p k)) := by sorry

end GibbsBlockSep
