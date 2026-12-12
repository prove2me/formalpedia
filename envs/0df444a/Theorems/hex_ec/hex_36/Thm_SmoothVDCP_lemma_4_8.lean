-- Prove2me | Theorems.hex_ec.hex_36.Thm_SmoothVDCP_lemma_4_8
-- name    : SmoothVDCP.lemma_4_8
-- status  : Proved
-- author  : @agupte
-- created : 2026-12-12T06:46:55.778292+00:00
-- url     : https://prove2.me/theorems/ec36bbc7-541b-5626-9e4c-10bff30bf0d4
-- title:
--   Lemma 4.8 — a degree-$d$ relation lowers the degree modulo $A$
-- statement:
--   Let $p$ be a prime, $L$ an abelian group, and $\pi:L\to\mathbb F_p^r$ a surjective homomorphism; with $A=\ker\pi$, this identifies $L/A$ with $\mathbb F_p^r$. Let $1\le d<p$, let $f_1,\dots,f_\ell:\mathbb F_p\to L$ satisfy
--   $$\pi\bigl(f_i(x)\bigr)=\sum_{j=1}^{d}\binom{x}{j}\mathbf a_i^{(j)}\qquad(x\in\mathbb F_p)$$
--   for some $\mathbf a_i^{(j)}\in\mathbb F_p^r$, and let $\mathbf u\in\mathbb F_p^\ell$ be nonzero with $\sum_{i=1}^{\ell}u_i^{\,d}\,\mathbf a_i^{(d)}=\mathbf 0$. Then for every $\mathbf z\in\mathbb F_p^\ell$ there are $\mathbf b^{(1)},\dots,\mathbf b^{(d-1)}\in\mathbb F_p^r$ with
--   $$\pi\Bigl(\sum_{i=1}^{\ell}\bigl(f_i(z_i+tu_i)-f_i(z_i)\bigr)\Bigr)=\sum_{j=1}^{d-1}\binom{t}{j}\mathbf b^{(j)}\qquad(t\in\mathbb F_p).$$
--   For $d=1$ the right side is $0$.
--
--   This is the step that removes one degree of nonlinearity from the labels modulo $A$.
--
--   **Formalization Note** The quotient $\widehat H/A\cong\mathbb F_p^r$ is represented by a surjective homomorphism $\pi$ with kernel $A$, and $\widehat H$ by an arbitrary abelian group $L$ (equivalent). The hypothesis $\mathbf u\ne0$ comes from the setting of Lemma 4.5.
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §4.3, Lemma 4.8

import Mathlib
import Definitions.hex_91.hex_01.Def_SmoothVDCP_Algebra

namespace SmoothVDCP

/-- **Lemma 4.8**, arXiv:2611.18857v1, §4.3. Let `L` be the label group with a quotient
`L/A ≅ 𝔽_p^r`, given by a surjective homomorphism `π : L → 𝔽_p^r` (with kernel `A`). Suppose
`π(f_i(x)) = ∑_{j=1}^{d} \binom{x}{j} a_i^{(j)}` for `1 ≤ d < p`, and `u ≠ 0` satisfies
`∑_i u_i^d a_i^{(d)} = 0`. Then the combined label `g(t) = ∑_i (f_i(z_i + t u_i) - f_i(z_i))`
satisfies `π(g(t)) = ∑_{j=1}^{d-1} \binom{t}{j} b^{(j)}` for some `b^{(j)} ∈ 𝔽_p^r`. -/
theorem lemma_4_8 (p : ℕ) [Fact p.Prime] (L : Type*) [AddCommGroup L] (r : ℕ)
    (π : L →+ (Fin r → ZMod p)) (hπ : Function.Surjective π)
    (ℓ d : ℕ) (hd1 : 1 ≤ d) (hdp : d < p)
    (f : Fin ℓ → ZMod p → L) (a : Fin ℓ → ℕ → (Fin r → ZMod p))
    (hf : ∀ i x, π (f i x) = ∑ j ∈ Finset.Icc 1 d, binom x j • a i j)
    (u z : Fin ℓ → ZMod p) (hu : u ≠ 0) (h6 : ∑ i, (u i) ^ d • a i d = 0) :
    ∃ b : ℕ → (Fin r → ZMod p), ∀ t : ZMod p,
      π (∑ i, (f i (z i + t * u i) - f i (z i))) = ∑ j ∈ Finset.Icc 1 (d - 1), binom t j • b j := by
  sorry

end SmoothVDCP
