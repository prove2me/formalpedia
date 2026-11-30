-- Prove2me | Theorems.hex_e4.hex_09.Thm_FullHolant_Supplement_eq_F_30_matching_edges_are_equalities
-- name    : FullHolant.Supplement.eq_F_30_matching_edges_are_equalities
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:09:04.749247+00:00
-- url     : https://prove2.me/theorems/e409523a-32b1-51b1-bb09-61d2f93a1217
-- title:
--   (F.30) — every edge $pq\in W_f$ is a global equality constraint: $\mathrm{supp}(\tilde f)\subseteq\{z : z_p=z_q\}$
-- statement:
--   Let $F:\{0,1\}^n\to\mathbb C$ with $n\ge5$, and let $\Phi\subseteq\mathbb C$ be a set of phases containing three distinct elements. For distinct variables $i,j$, a phase $s$ and a string $x$, write the phase contraction (Equation (F.26)) as
--   $$c^{s}_{ij}(x)=F(x_{i,j\leftarrow0})-s\,F(x_{i,j\leftarrow1}),$$
--   where $x_{i,j\leftarrow b}$ sets both coordinates $i,j$ to $b$. Write $a_S=F(\mathbf 1_S)$. Assume:
--
--   1. **(Lemma F.6.24)** for every pair $i\ne j$, there is a map $\sigma$ without fixed points on the residual variables $[n]\setminus\{i,j\}$ (the common matching) such that every nonzero contraction $c^{s}_{ij}$, $s\in\Phi$, has support exactly the matching coset $\{x : x_a=x_{\sigma(a)}\text{ for every }a\notin\{i,j\}\}$;
--   2. **(Step 1)** $a_\emptyset\neq0$.
--
--   If $p\ne q$ is an edge of $W_f$, that is, $a_{pq}\neq0$, then
--   $$F(z)\neq0\ \Longrightarrow\ z_p=z_q .$$
--
--   This is Equation (F.30) in the proof of Theorem F.6.27. Together with the fact that $W_f$ is a perfect matching, it identifies $\tilde f$ with a logical coefficient tensor $h(t_1,\dots,t_r)$ on the common bits of the matching edges.
--
--   **Formalization Note.** $F$ stands for the Walsh tensor $\tilde f$. Strings on the residual variables are represented by full strings $x\in\{0,1\}^n$ whose coordinates $i,j$ are overwritten. The paper chooses equal coordinates outside $p,q$ using even parity and $n\ge6$. Here they are found by the pigeonhole principle among three variables outside $\{p,q\}$, which needs only $n\ge5$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.27, Step 2 ('Moreover, every pq ∈ W_f is a global equality constraint. Indeed, if some supported z had z_p ≠ z_q, choose equal coordinates i, j outside p, q, possible by even parity and n ≥ 6. The residual string violates the pq-edge in every nonzero (i, j)-contraction and therefore vanishes at all phases. Two phases of Equation (F.26) then make both lifts vanish, including z. Consequently pq ∈ W_f ⟹ supp(f̃) ⊆ {z : z_p = z_q}. (F.30)'), p.F-49 (PDF p.67); contraction formula (F.26) and Lemma F.6.24, p.F-47 (PDF p.65).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem eq_F_30_matching_edges_are_equalities {n : ℕ} (hn : 5 ≤ n) (f : (Fin n → Bool) → ℂ) (Φ : Set ℂ)
    (s₁ s₂ s₃ : ℂ) (h₁ : s₁ ∈ Φ) (h₂ : s₂ ∈ Φ) (h₃ : s₃ ∈ Φ)
    (h12 : s₁ ≠ s₂) (h23 : s₂ ≠ s₃) (h13 : s₁ ≠ s₃)
    (hmatch : ∀ i j : Fin n, i ≠ j → ∃ σ : Fin n → Fin n,
      (∀ a, a ≠ i → a ≠ j → σ a ≠ a) ∧
      ∀ s ∈ Φ, (∃ x : Fin n → Bool,
          f (Function.update (Function.update x i false) j false) -
            s * f (Function.update (Function.update x i true) j true) ≠ 0) →
        ∀ x : Fin n → Bool,
          (f (Function.update (Function.update x i false) j false) -
              s * f (Function.update (Function.update x i true) j true) ≠ 0 ↔
            ∀ a, a ≠ i → a ≠ j → x a = x (σ a)))
    (hF0 : f (fun _ => false) ≠ 0) (p q : Fin n) (hpq : p ≠ q)
    (hW : f (Function.update (Function.update (fun _ : Fin n => false) p true) q true) ≠ 0) :
    ∀ z : Fin n → Bool, f z ≠ 0 → z p = z q := by sorry

end FullHolant.Supplement
