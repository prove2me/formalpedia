-- Prove2me | Theorems.hex_e3.hex_a5.Thm_DistMonogamy_theorem_10
-- name    : DistMonogamy.theorem_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:48:42.850694+00:00
-- url     : https://prove2.me/theorems/e3a5502c-b5f3-5eae-8ee0-85bedcab4a9e
-- title:
--   Theorem 10 (Hastings' conjecture): $\mathcal N_\gamma$ cannot simulate $\mathcal N_\lambda$ for $\gamma<\lambda\le1/2$
-- statement:
--   Let $0\le\gamma<\lambda\le\frac12$ be transmission probabilities. The quantum erasure channel $\mathcal N_\gamma$ (input $\mathbb C^{d'}$) cannot simulate the erasure channel $\mathcal N_\lambda$ (input $\mathbb C^d$, $d\ge2$): there are no sequences of encoder channels $\mathcal E_n:\mathbb C^d\to(\mathbb C^{d'})^{\otimes n}$ and decoder channels $\mathcal D_n:(\mathbb C^{d'}\oplus\mathbb C)^{\otimes n}\to\mathbb C^d\oplus\mathbb C$ with
--   $$\lim_{n\to\infty}\tfrac12\big\|J_{\mathcal N_\lambda}-J_{\mathcal D_n\circ\mathcal N_\gamma^{\otimes n}\circ\mathcal E_n}\big\|_1=0.$$
--
--   Differences from the source:
--   - generalization: resource N_γ with the same input dimension d as the target N_λ → resource input dimension d' arbitrary, target input dimension d; reason: the proof (Lemma 7 for N_γ of any dimension, Corollary 4, Lemmas 5–6, Lemma 8 / Proposition 17 for the target) never uses d' = d; d' = d gives the paper's statement
--   - reading: d = dim A (no lower bound printed) → 2 ≤ d; reason: the statement is about extracting an EPR pair with A and the paper's bounds divide by d − 1; at d = 1, ρ^λ is a classical state that a channel can prepare outright, so the statement fails; d ≥ 2 is the implicit standing assumption
--   - encoding: encoders E_n : A′ → A^{⊗n}, decoders D_n : B^{⊗n} → B′, n ≥ 1 → channels E n : MatrixMap (Fin d) (Fin n → Fin d') ℂ, D n on Fin n → (Fin d' ⊕ Unit), indexed by n : ℕ from 0; reason: A^{⊗n} is the index type Fin n → A; the n = 0 term does not affect a limit
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Theorem 10, p. 4

import Mathlib
import Definitions.hex_ea.hex_1e.Def_DistMonogamy_Simulates
import Definitions.hex_f1.hex_85.Def_DistMonogamy_Erasure

set_option autoImplicit false

namespace DistMonogamy

/-- Theorem 10 (Hastings' conjecture), arXiv:2607.08591v2, p. 4. For transmission
probabilities `0 ≤ γ < λ ≤ 1/2`, the quantum erasure channel `N_γ` cannot simulate `N_λ`:
there are no encoder and decoder channels `E_n`, `D_n` with
`½ ‖J_{N_λ} − J_{D_n ∘ N_γ^{⊗n} ∘ E_n}‖₁ → 0`. The target `N_λ` has input `ℂ^d` with
`d ≥ 2`; the resource `N_γ` has input `ℂ^{d'}` of any dimension. -/
theorem theorem_10 (d d' : ℕ) (hd : 2 ≤ d) (γ lam : ℝ) (hγ : 0 ≤ γ) (hγlam : γ < lam)
    (hlam : lam ≤ 1 / 2) :
    ¬ Simulates (erasureChannel d' γ) (erasureChannel d lam) := by sorry

end DistMonogamy
