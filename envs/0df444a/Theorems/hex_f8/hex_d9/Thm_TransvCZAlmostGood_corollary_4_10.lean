-- Prove2me | Theorems.hex_f8.hex_d9.Thm_TransvCZAlmostGood_corollary_4_10
-- name    : TransvCZAlmostGood.corollary_4_10
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:31.37098+00:00
-- url     : https://prove2.me/theorems/f8d9c0cc-9891-5b38-8727-f67b5e0a77ab
-- title:
--   Corollary 4.10 — extendability and product expansion pass to duals and mixtures when $\nu_i\le1/2$
-- statement:
--   Let $t\ge2$, let $C_i=\mathrm{RS}_q(E_i,m_i)$ be punctured RS codes on distinct evaluation points with $m_i\le n/2$ ($\nu_i\le1/2$), and let $\epsilon>0$. Suppose every $\epsilon$-closed $M\subseteq[n]^t$ is extendable for $C_1\otimes\cdots\otimes C_t$. Then
--   1. every $\epsilon$-closed $M$ is extendable for $C_1^\times\otimes\cdots\otimes C_t^\times$ for every choice of $C_i^\times\in\{C_i,C_i^\perp\}$ (in particular for $C_1^\perp\otimes\cdots\otimes C_t^\perp$);
--   2. every collection $(C_1^\times,\dots,C_t^\times)$ is product-expanding with the bound $\epsilon^t/(t(2t+1)^t)$ that Lemma 2.22 gives for $(C_1^\perp,\dots,C_t^\perp)$.
--
--   Differences from the source:
--   - reading: "product-expanding with at least the same ρ as (C_1^⊥, …, C_t^⊥)" → ρ(C_1^×,…,C_t^×) ≥ ϵ^t/(t(2t+1)^t), the bound of Lemma 2.22 for (C^⊥); reason: the conclusion is derived "as a result" of extendability through Lemma 2.22; the literal reading ρ(C^×) ≥ ρ(C^⊥) is not what the argument gives
--   - encoding: ν_i ≤ 1/2 with m_i = ν_i n → 2 m_i ≤ n; reason: same condition
--   - reading: ϵ (a small constant) → 0 < ϵ; reason: for ϵ ≤ 0 the only ϵ-closed set is the whole grid and the bounds ϵ^t/… are meaningless; the paper always takes ϵ small and positive
--   - encoding: t (the dimension of Theorem 1.2) → 2 ≤ t; reason: Theorem 1.2 fixes t ≥ 2
--   - encoding: ρ(C_1,…,C_t) ≥ v → IsProductExpanding v (C_1,…,C_t); reason: ρ(·) is the largest ρ for which the codes are ρ-product-expanding (the maximum exists over a finite field), so ρ ≥ v iff v-product-expanding
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Corollary 4.10, eq. (4.115), p. 31

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid

namespace TransvCZAlmostGood

open RandProdExp.TwoSided in
/-- Corollary 4.10: if `ν_i ≤ 1/2` (`2 m_i ≤ n`) and every `ϵ`-closed set is extendable for
`C_1 ⊗ ⋯ ⊗ C_t` (punctured RS codes), then every `ϵ`-closed set is extendable for every combination
`C_1^× ⊗ ⋯ ⊗ C_t^×` of the codes and their duals, and every such collection `(C_1^×, …, C_t^×)` is
product-expanding with the bound `ϵ^t / (t(2t+1)^t)` that Lemma 2.22 gives for `(C_1^⊥, …, C_t^⊥)`. -/
theorem corollary_4_10 {F : Type} [Field F] [Fintype F] [CharP F 2] (t n : ℕ) (ht : 2 ≤ t)
    (x : Fin t → Fin n → F) (hx : ∀ i, Function.Injective (x i)) (m : Fin t → ℕ)
    (hm : ∀ i, 2 * m i ≤ n) (ε : ℝ) (hε : 0 < ε)
    (hext : ∀ M : Set (Fin t → Fin n), EpsClosed ε M → Extendable M (fun i => rsCode (x i) (m i))) :
    (∀ b : Fin t → Bool, ∀ M : Set (Fin t → Fin n), EpsClosed ε M →
      Extendable M (fun i => codeOrDual (b i) (rsCode (x i) (m i)))) ∧
    ∀ b : Fin t → Bool, IsProductExpanding (ε ^ t / (t * (2 * t + 1) ^ t))
      (fun i => codeOrDual (b i) (rsCode (x i) (m i))) := by sorry

end TransvCZAlmostGood
