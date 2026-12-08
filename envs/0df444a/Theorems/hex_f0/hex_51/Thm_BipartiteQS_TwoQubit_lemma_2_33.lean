-- Prove2me | Theorems.hex_f0.hex_51.Thm_BipartiteQS_TwoQubit_lemma_2_33
-- name    : BipartiteQS.TwoQubit.lemma_2_33
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:23:42.352183+00:00
-- url     : https://prove2.me/theorems/f0518230-6403-5a21-8be8-13a85d39f169
-- title:
--   Lemma 2.33 — if $g_{\mu\nu\lambda}\ne0$, the frames $\mu''_i=n\lambda_1-\mu_{m-i+1}$, $\nu''_i=m\lambda_1-\nu_{n-i+1}$, $\lambda''_i=\lambda_1-\lambda_{mn-i+1}$ have $g\ne0$
-- statement:
--   Let $\mu,\nu,\lambda$ be Young diagrams with at most $m$, $n$ and $mn$ rows and a total number of $k$ boxes each, with $g_{\mu\nu\lambda}\ne0$. Then the integer vectors
--   $$\mu''_i=n\lambda_1-\mu_{m-i+1}\ (i\le m),\qquad \nu''_i=m\lambda_1-\nu_{n-i+1}\ (i\le n),\qquad \lambda''_i=\lambda_1-\lambda_{mn-i+1}\ (i\le mn)$$
--   (2.75)–(2.77) are Young frames, i.e. nonnegative and nonincreasing (they then share the number $K=mn\lambda_1-k$ of boxes), and $g_{\mu''\nu''\lambda''}\ne0$.
--
--   Differences from the source:
--   - encoding: g_{µνλ} defined by (2.2) → g_{µνλ} as the multiplicity of V_λ in V_µ ⊗ V_ν (2.8); reason: the thesis proves (2.2) ⇔ (2.8), pp. 36–37
--   - encoding: "µ'', ν'', λ'' are Young frames" → there exist K and frames µ'', ν'', λ'' of K boxes with m, n, mn rows whose rows, as integers, equal nλ₁ − µ_{m−i+1}, mλ₁ − ν_{n−i+1}, λ₁ − λ_{mn−i+1}; reason: the formulas are evaluated in ℤ, so nonnegativity is part of the claim and no truncated subtraction hides a negative entry; the common box count is forced by the formulas
--   - encoding: λ₁ → the first row of λ, read as 0 when m·n = 0; reason: the thesis's m, n are dimensions ≥ 1; for m·n = 0 all diagrams are empty and λ₁ is otherwise undefined
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Lemma 2.33, p. 76

import Mathlib
import Definitions.hex_82.hex_d1.Def_BipartiteQS_TwoQubit_Kronecker

set_option autoImplicit false

namespace BipartiteQS.TwoQubit

/-- **Lemma 2.33** (p. 76). Let `µ, ν, λ` be frames of `k` boxes with at most `m`, `n` and `mn`
rows and `g_{µνλ} ≠ 0`. Then the integer vectors `µ''ᵢ = nλ₁ − µ_{m−i+1}` (2.75),
`ν''ᵢ = mλ₁ − ν_{n−i+1}` (2.76) and `λ''ᵢ = λ₁ − λ_{mn−i+1}` (2.77) are Young frames (with a
common number `K` of boxes) and `g_{µ''ν''λ''} ≠ 0`. -/
theorem lemma_2_33 {k m n : ℕ} (mu : Frame k m) (nu : Frame k n) (la : Frame k (m * n))
    (hg : BipartiteQS.Semigroup.kron mu nu la ≠ 0) :
    ∃ (K : ℕ) (mu'' : Frame K m) (nu'' : Frame K n) (la'' : Frame K (m * n)),
      (∀ i, (mu''.1 i : ℤ) = revShift (n * la.row 0) mu i) ∧
      (∀ i, (nu''.1 i : ℤ) = revShift (m * la.row 0) nu i) ∧
      (∀ i, (la''.1 i : ℤ) = revShift (la.row 0) la i) ∧
      BipartiteQS.Semigroup.kron mu'' nu'' la'' ≠ 0 := by sorry

end BipartiteQS.TwoQubit
