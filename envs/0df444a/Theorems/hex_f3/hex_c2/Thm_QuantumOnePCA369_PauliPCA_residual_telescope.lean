-- Prove2me | Theorems.hex_f3.hex_c2.Thm_QuantumOnePCA369_PauliPCA_residual_telescope
-- name    : QuantumOnePCA369.PauliPCA.residual_telescope
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:57:02.925728+00:00
-- url     : https://prove2.me/theorems/f3c2a9e1-51f6-5dc1-9d15-09e0dc83eaf4
-- title:
--   Telescoping the residual recursion (5) over the layers (proof of Lemma 4.3)
-- statement:
--   Let $r_\ell,d_\ell:\{0,1\}^\ell\to\mathbb R$ be real-valued functions on bit strings of each length $\ell$, and let $1\le a\le L$. Suppose that for every layer $1\le\ell<L$ and every prefix $s\in\{0,1\}^\ell$,
--   $$r_\ell(s)=r_{\ell+1}(s0)+r_{\ell+1}(s1)+d_\ell(s),$$
--   and that $r_L\equiv0$ on the last layer. Then
--   $$\sum_{s\in\{0,1\}^a}r_a(s)=\sum_{\ell=a}^{L-1}\ \sum_{s\in\{0,1\}^\ell}d_\ell(s).$$
--
--   In the proof of Lemma 4.3, $r_s=\|(I-\Pi_s)|\psi_s\rangle\|_2^2$ is the pruning residual and $d_s=\|(I-\Pi_s)\tilde\Pi_s|\psi_s\rangle\|_2^2$ is the loss of layer $\ell$ at prefix $s$. Equation (5) is the recursion, and equation (6) is the vanishing of the residuals at layer $\ell_0$. The theorem is the step "by induction and (6)": the total residual at the top equals the sum of the per-layer pruning losses.
--
--   **Formalization Note** $s0,s1$ are `childBits (ℓ+1) s 0` and `childBits (ℓ+1) s 1`, and the layer sum runs over `Finset.Ico a L`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (pp. 16–17): equation (5) $r_s=r_{s0}+r_{s1}+\|(I-\Pi_s)\tilde\Pi_s|\psi_s\rangle\|_2^2$, equation (6) $\sum_{s\in\{0,1\}^{\ell_0}}r_s=0$, and "By induction and (6), ..." (p. 17)

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem residual_telescope :
    ∀ (r d : (ℓ : ℕ) → Bits ℓ → ℝ) (a L : ℕ), 1 ≤ a → a ≤ L →
      (∀ ℓ, 1 ≤ ℓ → ℓ < L → ∀ s : Bits ℓ,
        r ℓ s = r (ℓ + 1) (childBits (ℓ + 1) s 0) + r (ℓ + 1) (childBits (ℓ + 1) s 1) + d ℓ s) →
      (∀ s : Bits L, r L s = 0) →
      ∑ s : Bits a, r a s = ∑ ℓ ∈ Finset.Ico a L, ∑ s : Bits ℓ, d ℓ s := by sorry

end QuantumOnePCA369.PauliPCA
