-- Prove2me | Theorems.hex_e5.hex_60.Thm_QAdviceGoodCodes_corollary_5_20
-- name    : QAdviceGoodCodes.corollary_5_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:01:28.256879+00:00
-- url     : https://prove2.me/theorems/e5606709-6323-5e20-ad3f-dc4863d2cc95
-- title:
--   Corollary 5.20 (p. 17): the second error term of Lemma 5.10 is at most μ(λ) in expectation
-- statement:
--   Let $C\subseteq\Sigma^n=(\mathbb F_q^s)^n$ be $\mathbb F_q$-linear ($s\ge1$), $\mathrm{Dec}_{C^\perp}:\Sigma^n\to\Sigma^n$, $S\subseteq\{0,1\}^n$, $p\in[0,1]$, $\mu:\mathbb N\to\mathbb R$, and suppose $(C,\mathrm{Dec}_{C^\perp})$ is $(p,\mu,S)$-good. Then for all $\lambda\in\mathbb N$ and $b\in S$,
--   $$\mathbb E_{H\leftarrow\mathrm{Bias}_{n,p,\Sigma}}\Big[\sum_{z\in\Sigma^n}\Big|\sum_{u\in C^\perp,\,e\in\mathcal B:\,u+e=z}\hat V(u)\,\hat W^{H,b}(e)\Big|^2\Big]\le\mu(\lambda).$$
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.09385v2, Corollary 5.20, p. 17

import Mathlib
import Definitions.hex_6c.hex_5f.Def_QAdviceGoodCodes_Fourier

set_option autoImplicit false

namespace QAdviceGoodCodes

open Classical in
/-- **Corollary 5.20** (arXiv:2602.09385v2, p. 17). If `(C, Dec_{C^⊥})` is `(p, μ, S)`-good, then
for all `λ ∈ ℕ` and `b ∈ S`,
`E_{H ← Bias_{n,p,Σ}}[∑_z |∑_{u ∈ C^⊥, e ∈ ℬ : u + e = z} V̂(u) · Ŵ^{H,b}(e)|²] ≤ μ(λ)`. -/
theorem corollary_5_20 {F : Type} [Field F] [Fintype F] [DecidableEq F] {n s : ℕ} (hs : 1 ≤ s)
    (C : Submodule F (Word (Fin n) s F)) (Dec : Word (Fin n) s F → Word (Fin n) s F)
    (S : Set (Fin n → Bool)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : ℕ → ℝ)
    (hgood : IsGood (C : Set (Word (Fin n) s F)) Dec p μ S) :
    ∀ lam : ℕ, ∀ b ∈ S,
      biasExp p (fun H : Fin n → (Fin s → F) → Bool =>
        ∑ z, ‖∑ u, ∑ e, if u ∈ dual (C : Set (Word (Fin n) s F)) ∧
            e ∈ badSet (C : Set (Word (Fin n) s F)) Dec ∧ u + e = z
          then fourier (codeInd (C : Set (Word (Fin n) s F))) u * fourier (WHb H b) e else 0‖ ^ 2)
        ≤ μ lam := by sorry

end QAdviceGoodCodes
