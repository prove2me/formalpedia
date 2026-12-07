-- Prove2me | Theorems.hex_e3.hex_fa.Thm_SignOpNorm_thm1_main
-- name    : SignOpNorm.thm1_main
-- status  : Proved
-- author  : @mathandai2026
-- created : 2026-12-07T12:56:02.764799+00:00
-- url     : https://prove2.me/theorems/e3fa2e4c-984d-5671-87d5-668edca1fa13
-- title:
--   Theorem 1: $\|J\|_0=2$, $\|J\|_1=4-2\sqrt3$, $\|J\|_k=\tfrac12$ ($k\ge2$)
-- statement:
--   Let $I=[-1,1]$, $J(f)=\int_{-1}^1\operatorname{sign}(x)f(x)\,dx$, $N_k(f)=\sum_{j=0}^k\max_I|f^{(j)}|$, and
--   $$M_0=2,\qquad M_1=4-2\sqrt3\approx0.5359,\qquad M_k=\tfrac12\ (k\ge2).$$
--   For every $k\in\mathbb N_0$:
--
--   1. **(U)** $|J(f)|\le M_k\,N_k(f)$ for every $f\in C^k(I)$;
--   2. **(L)** for every $\varepsilon>0$ there is $f\in C^k(I)$, $f\not\equiv0$ on $I$, with $|J(f)|\ge(M_k-\varepsilon)N_k(f)$;
--   3. **(E)** if $k\in\{0,1\}$, no $f\in C^k(I)$ with $f\not\equiv0$ on $I$ satisfies $|J(f)|=M_kN_k(f)$; if $k\ge2$, then for $f\in C^k(I)$ with $f\not\equiv0$ on $I$,
--   $$|J(f)|=\tfrac12N_k(f)\iff\exists\,\lambda\ne0\ \forall x\in I:\ f(x)=\lambda x;$$
--   4. $M_k$ is the least upper bound of $\{|J(f)|/N_k(f): f\in C^k(I),\ f\not\equiv0\text{ on }I\}$, i.e. $\|J\|_k=M_k$;
--   5. the supremum is attained (some $f\not\equiv0$ in $C^k(I)$ has $|J(f)|=M_kN_k(f)$) if and only if $k\ge2$.
--
--   Consequently $\|J\|_0=2$ and $\|J\|_1=4-2\sqrt3$ are not attained, while $\|J\|_k=\tfrac12$ for $k\ge2$ is attained exactly by the functions $x\mapsto\lambda x$, $\lambda\ne0$.
-- source:
--   Unpublished research note "Operator Norm of Integration Against the Sign Function on C^k([-1,1])" (2026), Section 1, Theorem 1 (main result), including the closing 'Consequently' sentence and (D4)

import Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic
open SignOpNorm

namespace SignOpNorm

theorem thm1_main (k : ℕ) :
    -- (U)
    (∀ f : ℝ → ℝ, IsCk k f → |J f| ≤ Mk k * normCk k f) ∧
    -- (L)
    (∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ, IsCk k f ∧ (∃ x ∈ I, f x ≠ 0) ∧
      (Mk k - ε) * normCk k f ≤ |J f|) ∧
    -- (E), k ∈ {0, 1}
    (k ≤ 1 → ∀ f : ℝ → ℝ, IsCk k f → (∃ x ∈ I, f x ≠ 0) → |J f| ≠ Mk k * normCk k f) ∧
    -- (E), k ≥ 2
    (2 ≤ k → ∀ f : ℝ → ℝ, IsCk k f → (∃ x ∈ I, f x ≠ 0) →
      (|J f| = 1 / 2 * normCk k f ↔ ∃ t : ℝ, t ≠ 0 ∧ ∀ x ∈ I, f x = t * x)) ∧
    -- ‖J‖_k = M_k
    IsLUB (quotientSet k) (Mk k) ∧
    -- the supremum is attained iff k ≥ 2
    ((∃ f : ℝ → ℝ, IsCk k f ∧ (∃ x ∈ I, f x ≠ 0) ∧ |J f| = Mk k * normCk k f) ↔ 2 ≤ k) := by sorry

end SignOpNorm
