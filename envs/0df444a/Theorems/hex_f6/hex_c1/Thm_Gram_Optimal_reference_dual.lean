-- Prove2me | Theorems.hex_f6.hex_c1.Thm_Gram_Optimal_reference_dual
-- name    : Gram.Optimal.reference_dual
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-19T08:45:07.938976+00:00
-- url     : https://prove2.me/theorems/f6c1ea78-45eb-5b0c-a1b3-42e3b80687c8
-- title:
--   Reference duality for the optimal level vector
-- statement:
--   If $(q,Y)$ is optimal for $(l,b,L)$ and $(w,Z)$ is a finite nonnegative reference with $\sum_s w_s(Z_s\cdot x)^{2k}=(\sum x_i^2)^k$, then $L=1/H(b)$ and $b$ minimises $H(a)=\sum_s w_s(\sum_i a_i^2Z_{si}^2)^k$ on $\{l\cdot a=1\}$.
-- source:
--   child lemma of Gram.MatrixProof.main

import Definitions.hex_52.hex_4d.Def_GramFrameFiniteModel

theorem Gram.Optimal.reference_dual {I S T : Type} [Fintype I] [Fintype S] [Fintype T] {k : ℕ} {l b : I → ℝ} {L : ℝ} {q : T → ℝ} {Y : T → I → ℝ}
    (hk : 2 ≤ k) (h : Gram.Optimal k l b L q Y) {w : S → ℝ} {Z : S → I → ℝ} (R : Gram.Ref k w Z) :
    L = (Gram.obj k w Z b)⁻¹ ∧ ∀ y : I → ℝ, Gram.dot l y = 1 → Gram.obj k w Z b ≤ Gram.obj k w Z y := by sorry
