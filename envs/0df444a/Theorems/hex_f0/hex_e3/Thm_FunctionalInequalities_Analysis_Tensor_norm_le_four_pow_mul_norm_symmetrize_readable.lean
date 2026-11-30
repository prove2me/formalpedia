-- Prove2me | Theorems.hex_f0.hex_e3.Thm_FunctionalInequalities_Analysis_Tensor_norm_le_four_pow_mul_norm_symmetrize_readable
-- name    : FunctionalInequalities.Analysis.Tensor.norm_le_four_pow_mul_norm_symmetrize_readable
-- status  : Proved
-- author  : @Lazyfill
-- created : 2026-10-26T13:03:14.68877+00:00
-- url     : https://prove2.me/theorems/f0e3d670-24f7-4ef8-927b-cc5e41de1898
-- title:
--   Four-Power Coordinate Tensor Symmetrization Bound
-- statement:
--   Let $n,k,d\in\mathbb N$ with $3d\le k$, and let $A$ be a tensor in `Coord n k`, equivalently a real Hilbert–Schmidt tensor with $k$ index positions over $\operatorname{Fin}(n)$. Assume:
--   1. $A$ is invariant under permutations fixing every position outside the first $d$ slots.
--   2. $A$ is invariant under permutations fixing every position outside slots $d$ through $3d-1$.
--
--   Then
--
--   $$
--   \|A\|\le 4^d\,\|\operatorname{symmetrize}(n,k,2d,A)\|.
--   $$
--
--   The estimate leaves all positions after the first $3d$ untouched and allows $n=0$; the type itself does not require $d>0$.
--
--   **Original Lean declaration header**
--
--   Within namespace `FunctionalInequalities.Analysis.Tensor`. Shown in its original module context. Proof omitted.
--
--   ```lean
--   theorem norm_le_four_pow_mul_norm_symmetrize {n k d : ℕ} (hk : 3 * d ≤ k) (A : Coord n k)
--       (h₁ : ∀ σ ∈ fixingOutside (slots k 0 d), slotRep n k σ A = A)
--       (h₂ : ∀ σ ∈ fixingOutside (slots k d (3 * d)), slotRep n k σ A = A) :
--       ‖A‖ ≤ (4 : ℝ) ^ d * ‖symmetrize n k (2 * d) A‖
--   ```
--
--   **Module navigation**
--
--   Module: [`Analysis/Tensor/Coordinate`](https://prove2.me/theorems/024d1767-7544-4265-9acb-d8fe6f0df92f).
--
--   Definition modules: [`Analysis/Tensor/Symmetrization`](https://prove2.me/theorems/8547f114-355c-49be-8989-b3003d84814f).
--
--   Supporting theorems: [`card_slots`](https://prove2.me/theorems/bb7f2252-e4b8-450e-8add-eea118a83e46), [`norm_le_four_pow_mul_norm_blockAverage`](https://prove2.me/theorems/9105d9b3-66ee-4045-906c-b84556304fa1).
--
--   Previous: [`card_slots`](https://prove2.me/theorems/bb7f2252-e4b8-450e-8add-eea118a83e46) · Next: [`sum_sq_blocks_le`](https://prove2.me/theorems/4c57808a-480e-483b-b687-b1b06f6ba0cf).
--
--   [Source excerpt, lines 88–91](https://github.com/human-ai-mathematics/kls-lean/blob/408915fd28eb892a7093fa5df6f6c2699e9de144/formalization/FunctionalInequalities/Analysis/Tensor/Coordinate.lean#L88-L91) · Frozen source `408915f`.
--
--   **Literature**
--
--   This formalizes Lemma 2.2 of Bizeul–Klartag–Lehec (arXiv:2610.05474v1), p. 9.
-- source:
--   Source: Bizeul–Klartag–Lehec, Presenting a proof of the Kannan–Lovász–Simonovits conjecture (arXiv:2610.05474v1), Lemma 2.2, p. 9. Lean source: https://github.com/human-ai-mathematics/kls-lean/blob/408915f/formalization/FunctionalInequalities/Analysis/Tensor/Coordinate.lean#L85-L125 (repository human-ai-mathematics/kls-lean, commit 408915f, module `FunctionalInequalities.Analysis.Tensor.Coordinate`, declaration `FunctionalInequalities.Analysis.Tensor.norm_le_four_pow_mul_norm_symmetrize`; the repository is private at upload time).

import Definitions.hex_02.hex_4d.Def_KLSModular_FunctionalInequalities_Analysis_Tensor_Coordinate

theorem FunctionalInequalities.Analysis.Tensor.norm_le_four_pow_mul_norm_symmetrize_readable {n k d : ℕ} (hk : 3 * d ≤ k) (A : Coord n k)
    (h₁ : ∀ σ ∈ fixingOutside (slots k 0 d), slotRep n k σ A = A)
    (h₂ : ∀ σ ∈ fixingOutside (slots k d (3 * d)), slotRep n k σ A = A) :
    ‖A‖ ≤ (4 : ℝ) ^ d * ‖symmetrize n k (2 * d) A‖ := by sorry
