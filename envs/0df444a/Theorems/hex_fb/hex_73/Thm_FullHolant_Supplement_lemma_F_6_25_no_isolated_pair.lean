-- Prove2me | Theorems.hex_fb.hex_73.Thm_FullHolant_Supplement_lemma_F_6_25_no_isolated_pair
-- name    : FullHolant.Supplement.lemma_F_6_25_no_isolated_pair
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:20:28.924916+00:00
-- url     : https://prove2.me/theorems/fb7338ac-bf27-59a9-a0fb-326d0a64e7d9
-- title:
--   Lemma F.6.25 (proof) — an isolated component $\{1\}\sqcup\{2\}$ of $Z^{\mathrm{cyc}}_f$ is impossible
-- statement:
--   Let $F:\{0,1\}^n\to\mathbb C$ with $n\ge5$, and let $\Phi\subseteq\mathbb C$ be a set of phases. For distinct variables $i,j$, a phase $s$ and a string $x$, write the phase contraction (Equation (F.26)) as
--   $$c^{s}_{ij}(x)=F(x_{i,j\leftarrow0})-s\,F(x_{i,j\leftarrow1}).$$
--   Assume:
--
--   1. **(Lemma F.6.24)** for every pair $i\ne j$, there is a map $\sigma$ without fixed points on $[n]\setminus\{i,j\}$ such that every nonzero contraction $c^{s}_{ij}$, $s\in\Phi$, has support exactly the matching coset $\{x : x_a=x_{\sigma(a)}\text{ for every }a\notin\{i,j\}\}$;
--   2. **(an isolated zero edge)** $\{u,w\}$ is an edge of $Z^{\mathrm{cyc}}_f$, so every supported string has $x_u\ne x_w$, and $u,w$ have no other $Z^{\mathrm{cyc}}_f$-edges: for every $k\notin\{u,w\}$, both the $(u,k)$- and the $(w,k)$-contractions are nonzero at some phase in $\Phi$.
--
--   Then these hypotheses are contradictory.
--
--   This is the second step of the proof of Lemma F.6.25. Together with the bound on color classes, it leaves only components of shape $2+1$ and $2+2$ in $Z^{\mathrm{cyc}}_f$, which are then excluded through irreducibility.
--
--   **Formalization Note.** $F$ stands for the Walsh tensor $\tilde f$. Strings on the residual variables are represented by full strings whose two contracted coordinates are overwritten. The paper's variables $1,2$ are $u,w$ here. Five variables suffice: one for the $(w,t)$-contraction and two further $k$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.25 ('An isolated {1} ⊔ {2} is impossible. For every k ≥ 3, the all-zero string of a nonzero (1, k)-contraction has the unique lift x_1 = x_k = 1, whence f̃(e_1 + e_k) ≠ 0 (k = 3, ..., n). A nonzero (2, 3)-contraction then has each e_1 + e_k, k ≥ 4, by the unique lift x_2 = x_3 = 0. Its support matching would contain every {1, k}, impossible.'), p.F-48 (PDF p.66); contraction formula (F.26) and matching cosets (F.27), p.F-47 (PDF p.65).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_25_no_isolated_pair {n : ℕ} (hn : 5 ≤ n) (f : (Fin n → Bool) → ℂ) (Φ : Set ℂ)
    (hmatch : ∀ i j : Fin n, i ≠ j → ∃ σ : Fin n → Fin n,
      (∀ a, a ≠ i → a ≠ j → σ a ≠ a) ∧
      ∀ s ∈ Φ, (∃ x : Fin n → Bool,
          f (Function.update (Function.update x i false) j false) -
            s * f (Function.update (Function.update x i true) j true) ≠ 0) →
        ∀ x : Fin n → Bool,
          (f (Function.update (Function.update x i false) j false) -
              s * f (Function.update (Function.update x i true) j true) ≠ 0 ↔
            ∀ a, a ≠ i → a ≠ j → x a = x (σ a)))
    (u w : Fin n) (huw : u ≠ w) (hZ : ∀ x, f x ≠ 0 → x u ≠ x w)
    (hnz : ∀ k : Fin n, k ≠ u → k ≠ w →
      (∃ s ∈ Φ, ∃ x : Fin n → Bool,
        f (Function.update (Function.update x u false) k false) -
          s * f (Function.update (Function.update x u true) k true) ≠ 0) ∧
      (∃ s ∈ Φ, ∃ x : Fin n → Bool,
        f (Function.update (Function.update x w false) k false) -
          s * f (Function.update (Function.update x w true) k true) ≠ 0)) :
    False := by sorry

end FullHolant.Supplement
