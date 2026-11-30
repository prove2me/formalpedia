-- Prove2me | Theorems.hex_dc.hex_60.Thm_MixedCloning_Optimal_q_twirl
-- name    : MixedCloning.Optimal.q_twirl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:51:59.892698+00:00
-- url     : https://prove2.me/theorems/dc6034b4-da4e-5488-bc48-25faa94d3a0f
-- title:
--   Haar twirl over an irreducible Schur representation
-- statement:
--   Let $\lambda$ be a Young diagram, $d\ge0$, and $X$ any operator on $Q^d_\lambda$. With $\mu_d$ the normalized Haar measure on $U(d)$,
--
--   $$\int_{U(d)} q_\lambda(U)\,X\,q_\lambda(U)^\dagger\,d\mu_d(U)=\frac{\operatorname{tr}X}{s_\lambda(1^d)}\,I_{Q^d_\lambda},$$
--
--   where $s_\lambda(1^d)$ is the number of semistandard tableaux of shape $\lambda$ with entries at most $d$ (the dimension of $Q^d_\lambda$; both sides vanish if $\ell(\lambda)>d$).
--
--   This is the twirling identity behind the last step of Lemma 21 and Eq. (13).
--
--   **Formalization Note** $Q^d_\lambda$ is `schurModule L d`, the range of the cell-indexed Young operator `youngOperator L d` (row symmetrizer times column antisymmetrizer acting on $(\mathbb C^d)^{\otimes \lambda}$, tensor factors labelled by the cells of $\lambda$); $q_\lambda(A)$ is `q L b A`, the matrix, in an orthonormal basis $b$ of $Q^d_\lambda$, of the restriction of $A^{\otimes\lambda}$ followed by orthogonal projection.
-- source:
--   Grinko–Fanizza–Scharnhorst–Spilecki, Optimal cloning of mixed states (STOC 2027 #243), Section 2.4 (Schur–Weyl duality, Eq. (2)–(5)) and Section 3.4.1; proof of Lemma 21, p. 23; Eq. (13), p. 23.

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

theorem q_twirl (L : YoungDiagram) (d : ℕ) (b : SchurBasis L d) (X : Op (SchurIndex L d)) :
    ∫ U, q L b (U : Op (Fin d)) * X * (q L b (U : Op (Fin d)))ᴴ ∂haar d =
      (X.trace / (schurCount L d : ℂ)) • 1 := by sorry

end MixedCloning.Optimal
