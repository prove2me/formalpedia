-- Prove2me | Theorems.hex_e0.hex_56.Thm_SignOpNorm_thm1_case_k1
-- name    : SignOpNorm.thm1_case_k1
-- status  : Proved
-- author  : @mathandai2026
-- created : 2026-12-07T12:41:55.784409+00:00
-- url     : https://prove2.me/theorems/e056da51-dde3-5ab2-835c-ccd18fdb81ab
-- title:
--   Theorem 1, case $k=1$: $\|J\|_1=4-2\sqrt3$, not attained
-- statement:
--   Let $M=4-2\sqrt3\approx0.5359$. On $C^1(I)$ with the norm $N_1(f)=\max_I|f|+\max_I|f'|$:
--
--   1. **(U)** $|J(f)|\le M\,N_1(f)$ for every $f\in C^1(I)$;
--   2. **(L)** for every $\varepsilon>0$ there is $f\in C^1(I)$, $f\not\equiv0$ on $I$, with $|J(f)|\ge(M-\varepsilon)N_1(f)$;
--   3. **(E)** no $f\in C^1(I)$ with $f\not\equiv0$ on $I$ satisfies $|J(f)|=M\,N_1(f)$.
--
--   So the operator norm of $J$ on $C^1([-1,1])$ is $4-2\sqrt3$ and is not attained.
-- source:
--   Unpublished research note "Operator Norm of Integration Against the Sign Function on C^k([-1,1])" (2026), Section 1, Theorem 1, case k=1, parts (U), (L), (E)

import Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic
open SignOpNorm

namespace SignOpNorm

theorem thm1_case_k1 :
    (∀ f : ℝ → ℝ, IsCk 1 f → |J f| ≤ M * normCk 1 f) ∧
    (∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ, IsCk 1 f ∧ (∃ x ∈ I, f x ≠ 0) ∧
      (M - ε) * normCk 1 f ≤ |J f|) ∧
    (∀ f : ℝ → ℝ, IsCk 1 f → (∃ x ∈ I, f x ≠ 0) → |J f| ≠ M * normCk 1 f) := by sorry

end SignOpNorm
