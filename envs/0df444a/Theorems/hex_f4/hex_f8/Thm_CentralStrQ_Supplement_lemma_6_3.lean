-- Prove2me | Theorems.hex_f4.hex_f8.Thm_CentralStrQ_Supplement_lemma_6_3
-- name    : CentralStrQ.Supplement.lemma_6_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:23:23.770046+00:00
-- url     : https://prove2.me/theorems/f4f8e51c-3458-548c-b9c1-28f2bb5bb0ef
-- title:
--   Lemma 6.3 — prefix extension mapping queries under the alphabet mapping
-- statement:
--   Let $\sigma_1,\sigma_2\in\mathbb Z_{\ge2}$ with $\sigma_1\ge\sigma_2$ and $k=\lceil\log_{\sigma_2}\sigma_1\rceil$, and let $\mathrm{map}_{\sigma_1,\sigma_2}$ be the alphabet mapping of Definition 4.10 ($k$-digit base-$\sigma_2$ representation of each symbol). Let $m,\ell_1,\ell_2\in\mathbb Z_{\ge1}$ with $k\ell_1\le\ell_2$, let $W_1[1\,.\,.\,m]\in([0\,.\,.\,\sigma_1)^{\ell_1})^m$, and let $W_2[1\,.\,.\,m]$ be given by
--
--   $$W_2[j]=\mathrm{map}_{\sigma_1,\sigma_2}(W_1[j])\cdot 0^{\ell_2-k\ell_1}\qquad(j\in[1\,.\,.\,m]).$$
--
--   Consider any $X\in[0\,.\,.\,\sigma_1)^{<\ell_1}$ and $r\in\mathbb Z_{\ge1}$, and let $Y_0=\mathrm{map}_{\sigma_1,\sigma_2}(X)$. With the prefix queries of Definition 3.30 (where $\text{prefix-extension-mapping}_S(r,X)=(S[j][|X|+1],\ \text{prefix-special-rank}_S(j,|X|+1))$ for $j=\text{prefix-select}_S(r,X)$ when $j\ne\infty$ and $|X|<|S[j]|$, and $+\infty$ otherwise):
--
--   1. $\text{prefix-extension-mapping}_{W_1}(r,X)=+\infty$ if and only if $\text{prefix-extension-mapping}_{W_2}(r,Y_0)=+\infty$.
--   2. Suppose that $\text{prefix-extension-mapping}_{W_1}(r,X)=(a,s)$, let $c_1,\dots,c_k\in[0\,.\,.\,\sigma_2)$ satisfy $\mathrm{map}_{\sigma_1,\sigma_2}(a)=c_1\cdots c_k$, let $j=\text{prefix-select}_{W_1}(r,X)$ and $r_0=r$, and for $t\in[1\,.\,.\,k]$ let $Y_t=Y_0\cdot c_1\cdots c_t$ and $r_t=\text{prefix-special-rank}_{W_2}(j,|Y_t|)$. Then for every $t\in[1\,.\,.\,k]$
--   $$\text{prefix-extension-mapping}_{W_2}(r_{t-1},Y_{t-1})=(c_t,r_t),$$
--   and moreover
--   $$a=\sum_{t=1}^{k}c_t\,\sigma_2^{\,k-t},\qquad s=r_k.$$
--
--   Hence one prefix extension mapping query over the alphabet $[0\,.\,.\,\sigma_1)$ is answered by $k$ chained queries over $[0\,.\,.\,\sigma_2)$; this is the reduction used for Theorem 6.4.
--
--   **Formalization Note** Strings are lists of natural numbers with 1-based indices; $W_1\in([0\,.\,.\,\sigma_1)^{\ell_1})^m$ is `IsSeq σ₁ m ℓ₁ W₁`. The queries are the published `prefixExtMap` (with `none` for $+\infty$), `prefixSelect` and `prefixSpecialRank`; $c_t$ is entry $t-1$ of `mapSym σ₁ σ₂ a`, and $k$ = `Nat.clog σ₂ σ₁`.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 6.3, pp.54–55 (PDF pp.55–56)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays
import Definitions.hex_ec.hex_d2.Def_CentralStrQ_Supplement_PrefixQueries

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 6.3, pp.54–55 (PDF pp.55–56): "Let σ1, σ2 ∈ Z≥2 satisfy σ1 ≥ σ2, and denote k = ⌈log_{σ2} σ1⌉. Let m, ℓ1, ℓ2 ∈ Z≥1 satisfy kℓ1 ≤ ℓ2, and consider any sequence W1[1..m] ∈ ([0..σ1)^{ℓ1})^m. Let W2[1..m] be the sequence such that, for every j ∈ [1..m], it holds (see Definition 4.10): W2[j] = map_{σ1,σ2}(W1[j]) · 0^{ℓ2−kℓ1}. Consider any X ∈ [0..σ1)^{<ℓ1} and r ∈ Z≥1, and denote Y0 = map_{σ1,σ2}(X). Then, the following claims hold (see Definition 3.30): 1. It holds prefix-extension-mapping_{W1}(r, X) = +∞ ⟺ prefix-extension-mapping_{W2}(r, Y0) = +∞. 2. Suppose that prefix-extension-mapping_{W1}(r, X) = (a, s), and let c1, ..., ck ∈ [0..σ2) be the symbols satisfying map_{σ1,σ2}(a) = c1 ⋯ ck. Denote j = prefix-select_{W1}(r, X) and r0 = r. For every t ∈ [1..k], furthermore denote Yt = Y0 · c1 ⋯ ct and rt = prefix-special-rank_{W2}(j, |Yt|). Then, for every t ∈ [1..k], it holds prefix-extension-mapping_{W2}(r_{t−1}, Y_{t−1}) = (ct, rt). Moreover, a = Σ_{t=1}^k ct σ2^{k−t} and s = rk."

**Formalization Note.** Strings are `List ℕ` with 1-based positions, `T ∈ [0..σ)^*` is `IsStr σ T`, `⌈log_{σ₂} σ₁⌉` is `Nat.clog σ₂ σ₁`. A sequence `W ∈ ([0..σ)^ℓ)^m` is `IsSeq σ m ℓ W` (1-based indices). `map_{σ₁,σ₂}` is the published `mapSym` (symbols) / `mapStr` (strings). The prefix queries are the published `prefixExtMap` (value `none` for `+∞`), `prefixSelect` and `prefixSpecialRank`. `c_t` is entry `t − 1` of `mapSym σ₁ σ₂ a` (`getD`), `Y_t = Y₀ ++ (c₁⋯c_k).take t`, and `r_t` is `r` for `t = 0` and `prefix-special-rank_{W₂}(j, |Y_t|)` for `t ≥ 1`. -/
theorem lemma_6_3 (σ₁ σ₂ : ℕ) (h2 : 2 ≤ σ₂) (h12 : σ₂ ≤ σ₁) (m ℓ₁ ℓ₂ : ℕ) (hm : 1 ≤ m)
    (hℓ₁ : 1 ≤ ℓ₁) (hℓ₂ : 1 ≤ ℓ₂) (hkℓ : Nat.clog σ₂ σ₁ * ℓ₁ ≤ ℓ₂)
    (W₁ : List (List ℕ)) (hW₁ : IsSeq σ₁ m ℓ₁ W₁) (X : List ℕ) (hX : IsStr σ₁ X)
    (hXℓ : X.length < ℓ₁) (r : ℕ) (hr : 1 ≤ r) :
    let k := Nat.clog σ₂ σ₁
    let W₂ := W₁.map fun x => mapStr σ₁ σ₂ x ++ List.replicate (ℓ₂ - k * ℓ₁) 0
    let Y₀ := mapStr σ₁ σ₂ X
    (prefixExtMap W₁ r X = none ↔ prefixExtMap W₂ r Y₀ = none) ∧
    ∀ a s : ℕ, prefixExtMap W₁ r X = some (a, s) →
      let cs := mapSym σ₁ σ₂ a
      let j := prefixSelect W₁ r X
      let Y : ℕ → List ℕ := fun t => Y₀ ++ cs.take t
      let rk : ℕ → ℕ := fun t => if t = 0 then r else prefixSpecialRank W₂ j (Y t).length
      (∀ t : ℕ, 1 ≤ t → t ≤ k →
        prefixExtMap W₂ (rk (t - 1)) (Y (t - 1)) = some (cs.getD (t - 1) 0, rk t)) ∧
      a = ∑ t ∈ Finset.Icc 1 k, cs.getD (t - 1) 0 * σ₂ ^ (k - t) ∧ s = rk k := by sorry

end CentralStrQ.Supplement
