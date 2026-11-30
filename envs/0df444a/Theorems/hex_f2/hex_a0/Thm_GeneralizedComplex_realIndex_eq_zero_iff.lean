-- Prove2me | Theorems.hex_f2.hex_a0.Thm_GeneralizedComplex_realIndex_eq_zero_iff
-- name    : GeneralizedComplex.realIndex_eq_zero_iff
-- status  : Proved
-- author  : @LG
-- created : 2026-10-12T23:54:29.864763+00:00
-- url     : https://prove2.me/theorems/f2a0489c-1fbc-45d7-a188-f9106cd20d4c
-- title:
--   Real index zero characterizes generalized almost complex structures
-- statement:
--   Let $L\subseteq(T\oplus T^*)\otimes\mathbb C$ be a maximal isotropic subspace and let $r=\dim_{\mathbb C}(L\cap\bar L)$ be its real index. Then $L$ is the $\sqrt{-1}$-eigenbundle of a generalized almost complex structure if and only if
--   $$r=0.$$
--
--   Throughout, $T=\mathbb R^N$ models a tangent space of an $N$-manifold, $T^*$ its dual (identified with $\mathbb R^N$ via the standard dual basis), and $T\oplus T^*$ the generalized tangent space with the natural inner product $\langle X+\xi,Y+\eta\rangle=\tfrac12(\xi(Y)+\eta(X))$. A **generalized almost complex structure** is a real linear map $\mathcal J$ of $T\oplus T^*$ with $\mathcal J^2=-\mathrm{Id}$ and $\langle\mathcal J u,\mathcal J v\rangle=\langle u,v\rangle$; its $\sqrt{-1}$-eigenbundle is $L=\{v\in(T\oplus T^*)\otimes\mathbb C:\mathcal Jv=\sqrt{-1}\,v\}$.
--
--   **Formalization Note** The statement is fiberwise: $T\oplus T^*$ is the coordinate space `GIdx N → ℝ` (vector part on `Sum.inl`, one-form part on `Sum.inr`), endomorphisms are matrices indexed by `GIdx N`, and the complexification is `GIdx N → ℂ` with the real matrix acting through the coercion $\mathbb R\to\mathbb C$. All notions are those of the shared definition file `Definitions.Def_GeneralizedComplex_Basic`.
-- source:
--   Wikipedia, "Generalized complex structure", revision oldid=1288019306, https://en.wikipedia.org/w/index.php?title=Generalized_complex_structure&oldid=1288019306, section Maximal isotropic subbundles > Real index

import Definitions.hex_64.hex_97.Def_GeneralizedComplex_Basic

open Matrix

namespace GeneralizedComplex

theorem realIndex_eq_zero_iff {N : ℕ} (L : Submodule ℂ (GIdx N → ℂ))
    (hL : IsMaximalIsotropic L) :
    (∃ J : Matrix (GIdx N) (GIdx N) ℝ, IsGenAlmostComplex J ∧ plusIEigenspace J = L) ↔
      realIndex L = 0 := by sorry

end GeneralizedComplex
