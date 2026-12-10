-- Prove2me | Theorems.hex_e8.hex_f4.Thm_BipartiteQS_SchurWeyl_lemma_1_5
-- name    : BipartiteQS.SchurWeyl.lemma_1_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:00:11.056414+00:00
-- url     : https://prove2.me/theorems/e8f43803-822e-5613-a218-f39d6fd7b721
-- title:
--   Lemma 1.5 — the commutant of $\mathrm{End}(V)\otimes 1$ in $\mathrm{End}(V\otimes W)$ is $1\otimes\mathrm{End}(W)$
-- statement:
--   Let $V$ and $W$ be finite-dimensional complex vector spaces. The commutant of $A=\mathrm{End}(V)\otimes 1$ in $\mathrm{End}(V\otimes W)$ is $B=1\otimes\mathrm{End}(W)$. In other words, an operator $X$ on $V\otimes W$ commutes with every $A\otimes 1$ iff $X=1\otimes B$ for some $B\in\mathrm{End}(W)$.
--
--   Differences from the source:
--   - encoding: finite-dimensional V, W and End(V ⊗ W) → V = ℂ^m, W = ℂ^n with bases indexed by finite types m, n; operators as matrices, ⊗ as the Kronecker product; reason: choice of bases; same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Lemma 1.5, p. 5

import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra

set_option autoImplicit false

namespace BipartiteQS.SchurWeyl

open Matrix
open scoped Kronecker

/-- **Lemma 1.5** (Christandl, arXiv:quant-ph/0604183v1, p. 5). Let `V = ℂ^m` and `W = ℂ^n` be
finite-dimensional complex vector spaces (in bases indexed by the finite types `m`, `n`). The
commutant of `A = End(V) ⊗ 1` in `End(V ⊗ W)` is `B = 1 ⊗ End(W)`. -/
theorem lemma_1_5 (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    {X : Matrix (m × n) (m × n) ℂ |
        ∀ A : Matrix m m ℂ, (A ⊗ₖ (1 : Matrix n n ℂ)) * X = X * (A ⊗ₖ (1 : Matrix n n ℂ))} =
      Set.range fun B : Matrix n n ℂ => (1 : Matrix m m ℂ) ⊗ₖ B := by sorry

end BipartiteQS.SchurWeyl
