-- Prove2me | Theorems.hex_f7.hex_6f.Thm_ExplicitTensorBarrier694_Explicit_L34_selection
-- name    : ExplicitTensorBarrier694.Explicit.L34.selection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:42:06.801019+00:00
-- url     : https://prove2.me/theorems/f76f6817-526d-5846-8bbf-6cbea728053d
-- title:
--   Selecting covectors with monic block polynomials of distinct degrees (proof of Lemma 3.4)
-- statement:
--   Let $e\ge2$, $m\ge e^2$ and $s=2e-1$. Let $A=\mathbb C^{me^2}$ with basis $a_{i,\alpha}$ ($0\le i<m$, $0\le\alpha<e^2$), indexed in mixed radix by $a=ie^2+\alpha$, and let $F_i=\bigoplus_{i'\le i}A_{i'}^*$ be the covectors vanishing on all $a_{i',\alpha}$ with $i'>i$. If $W\subseteq A^*$ is a subspace of dimension $ms$, then there exist an index $0\le i<m$ and covectors $\varphi_1,\dots,\varphi_s\in W\cap F_i$ such that the polynomials
--
--   $$f_\ell(t)=\sum_{\alpha=0}^{e^2-1}\varphi_\ell(a_{i,\alpha})\,t^{\alpha}\qquad(1\le\ell\le s)$$
--
--   are monic, of pairwise distinct degrees, all of degree less than $e^2$; that is, $f=(f_\ell)$ satisfies the hypotheses of Definition 3.2.
--
--   The index $i$ is found by the pigeonhole principle applied to the filtration $W\cap F_0\subseteq\dots\subseteq W\cap F_{m-1}=W$, and the covectors by bringing the projections to $A_i^*$ into echelon form with respect to the position of the last nonzero coordinate. This is the first step of the proof of Lemma 3.4.
--
--   **Formalization Note** Covectors are arrays $\varphi_\ell:\mathrm{Fin}(me^2)\to\mathbb C$; membership in $F_i$ is the vanishing of $\varphi_\ell(a)$ whenever $\lfloor a/e^2\rfloor>i$, and $f_\ell$ is written as a sum over the coordinates $a$ with $\lfloor a/e^2\rfloor=i$ of $\varphi_\ell(a)\,t^{a\bmod e^2}$.
-- source:
--   Lovitz, Explicit tensors beyond the linear flattening barrier, STOC 2027 submission #694, proof of Lemma 3.4, p.9 (pigeonhole over F_i, echelon form, polynomials f_l monic of distinct degrees), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/694.pdf

import Mathlib
import Definitions.hex_3c.hex_53.Def_ExplicitTensorBarrier694_Explicit_Construction
import Definitions.hex_c6.hex_62.Def_ExplicitTensorBarrier694_Explicit_PolynomialFamily

namespace ExplicitTensorBarrier694.Explicit.L34

open ExplicitTensorBarrier694.Explicit

/-- Lovitz #694, proof of Lemma 3.4, p.9: pigeonhole over the block filtration F_i and an
echelon change of basis. Covectors are arrays over the mixed-radix index a = i e² + α. -/
theorem selection (e m : ℕ) (he : 2 ≤ e) (hm : e ^ 2 ≤ m)
    (W : Submodule ℂ (Fin (m * e ^ 2) → ℂ))
    (hW : Module.finrank ℂ W = m * (2 * e - 1)) :
    ∃ i : ℕ, i < m ∧ ∃ φ : Fin (2 * e - 1) → Fin (m * e ^ 2) → ℂ,
      (∀ l, φ l ∈ W) ∧
      (∀ (l : Fin (2 * e - 1)) (a : Fin (m * e ^ 2)), i < a.val / e ^ 2 → φ l a = 0) ∧
      PolynomialData e (fun l => ∑ a : Fin (m * e ^ 2),
        if a.val / e ^ 2 = i then
          Polynomial.C (φ l a) * Polynomial.X ^ (a.val % e ^ 2) else 0) := by sorry

end ExplicitTensorBarrier694.Explicit.L34
