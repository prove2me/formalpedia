-- Prove2me | Theorems.hex_dd.hex_c4.Thm_CoupledMinMaxHardness_lemma_D_4
-- name    : CoupledMinMaxHardness.lemma_D_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:12.888219+00:00
-- url     : https://prove2.me/theorems/ddc42de7-7e11-5c9b-9f50-14279d4a3851
-- title:
--   Lemma D.4 (corrected: A(z′)z for A(z′)ᵀz) — the maximal constraint residual is 2L-Lipschitz in z′ and convex in z
-- statement:
--   Let $n\ge1$, let $A:[0,1]^d\to[0,1]^{n\times d}$ be $L$-Lipschitz in the sense of footnote 6 ($\tilde z\mapsto A(\tilde z)z$ is $L$-Lipschitz on the cube for every $z\in[0,1]^d$) and $b:[0,1]^d\to[0,1]^n$ be $L$-Lipschitz. Let $G_i(z|z')=[A(z')z-b(z')]_i$ and $G(z|z')=\max_{i\in[n]}G_i(z|z')$. Then (i) for every $z\in[0,1]^d$, $z'\mapsto G(z|z')$ is $2L$-Lipschitz on $[0,1]^d$; (ii) for every $z'$, $z\mapsto G(z|z')$ is convex on $\mathbb R^d$.
--
--   Differences from the source:
--   - correction: Gᵢ(z|z′) := [A(z′)ᵀz − b(z′)]ᵢ → Gᵢ(z|z′) := [A(z′)z − b(z′)]ᵢ; reason: A(z′) is n × d, so A(z′)ᵀz is ill-typed; the proof (p. 36) uses (A(z̃)z)ᵢ; only ill-typed data are excluded
--   - encoding: i ∈ [n] → n ≥ 1; reason: a maximum over [n] presupposes n ≥ 1
--   - reading: G is 2L-Lipschitz in the second argument → for every z ∈ [0,1]^d, z′ ↦ G(z|z′) is 2L-Lipschitz on [0,1]^d; reason: A and b are defined, and A is Lipschitz (footnote 6), only for points of the cube
-- source:
--   arXiv:2411.03248v3, Lemma D.4, p. 36

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness

/-- **Lemma D.4** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Lemma D.4,
p. 36), with the transpose typo corrected. "Given an L-Lipschitz matrix valued function
A : [0, 1]^d → [0, 1]^{n×d} and a vector valued L-Lipschitz function b : [0, 1]^d → [0, 1]^n let
Gᵢ(z|z′) be defined as: Gᵢ(z|z′) := [A(z′)ᵀz − b(z′)]ᵢ, and let G(z|z′) := max_{i∈[n]} Gᵢ(z|z′).
Then the following holds: i) G is 2L-Lipschitz in the second argument; ii) G is convex in the first
argument."

**Formalization Note** `Gᵢ(z|z′) := [A(z′) z − b(z′)]ᵢ`: `A(z′)ᵀ z` is ill-typed for an `n × d`
matrix and the proof (p. 36) uses `(A(z̃)z)ᵢ`. `A` is `L`-Lipschitz in the sense of footnote 6
(`z̃ ↦ A(z̃) z` is `L`-Lipschitz on the cube for each `z ∈ [0,1]^d`); i) is for `z ∈ [0,1]^d` and
second arguments in the cube; `n ≥ 1`. -/
theorem lemma_D_4 {d n : ℕ} [NeZero n] (A : (Fin d → ℝ) → Matrix (Fin n) (Fin d) ℝ)
    (b : (Fin d → ℝ) → Fin n → ℝ) (L : ℝ)
    (hArange : ∀ z ∈ cube d, ∀ i j, A z i j ∈ Set.Icc (0 : ℝ) 1)
    (hbrange : ∀ z ∈ cube d, ∀ i, b z i ∈ Set.Icc (0 : ℝ) 1)
    (hA : ∀ z ∈ cube d, ∀ z1 ∈ cube d, ∀ z2 ∈ cube d,
      nrm (A z1 *ᵥ z - A z2 *ᵥ z) ≤ L * nrm (z1 - z2))
    (hb : ∀ z1 ∈ cube d, ∀ z2 ∈ cube d, nrm (b z1 - b z2) ≤ L * nrm (z1 - z2)) :
    (∀ z ∈ cube d, ∀ z1 ∈ cube d, ∀ z2 ∈ cube d,
      |Finset.univ.sup' Finset.univ_nonempty (fun i => (A z1 *ᵥ z - b z1) i) -
          Finset.univ.sup' Finset.univ_nonempty (fun i => (A z2 *ᵥ z - b z2) i)| ≤
        2 * L * nrm (z1 - z2)) ∧
    ∀ z' : Fin d → ℝ, ConvexOn ℝ Set.univ
      (fun z => Finset.univ.sup' Finset.univ_nonempty (fun i => (A z' *ᵥ z - b z') i)) := by sorry

end CoupledMinMaxHardness
