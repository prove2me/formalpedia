-- Prove2me | Theorems.hex_df.hex_d7.Thm_MixedCloning_Optimal_youngOperator_ssyt_ne_zero
-- name    : MixedCloning.Optimal.youngOperator_ssyt_ne_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:52:01.73817+00:00
-- url     : https://prove2.me/theorems/dfd7cb5e-0e34-5478-baae-615fd6e8e818
-- title:
--   Young symmetrizers do not annihilate semistandard words
-- statement:
--   Let $\lambda$ be a Young diagram, $d\ge0$, and $T$ a semistandard filling of $\lambda$ with entries in $\{1,\dots,d\}$ (weakly increasing along rows, strictly increasing down columns). Let $c_\lambda=\sum_{a\in R_\lambda}\sum_{b\in C_\lambda}\operatorname{sgn}(b)\,P(ab)$ be the Young symmetrizer acting on $(\mathbb C^d)^{\otimes\lambda}$ (tensor factors labelled by cells), and $e_T$ the basis tensor whose factor at cell $x$ is $e_{T(x)}$. Then
--
--   $$c_\lambda\, e_T\neq 0.$$
--
--   This is the nonvanishing part of the semistandard (Kostka) basis theorem; it provides the nonzero branching maps used for Gelfand–Tsetlin branching.
--
--   **Formalization Note** $Q^d_\lambda$ is `schurModule L d`, the range of the cell-indexed Young operator `youngOperator L d` (row symmetrizer times column antisymmetrizer acting on $(\mathbb C^d)^{\otimes \lambda}$, tensor factors labelled by the cells of $\lambda$); $q_\lambda(A)$ is `q L b A`, the matrix, in an orthonormal basis $b$ of $Q^d_\lambda$, of the restriction of $A^{\otimes\lambda}$ followed by orthogonal projection.
-- source:
--   Grinko–Fanizza–Scharnhorst–Spilecki, Optimal cloning of mixed states (STOC 2027 #243), Section 2.4 (Schur–Weyl duality, Eq. (2)–(5)) and Section 3.4.1; Section 3.4.1 (embedding maps $E_{\lambda'\subseteq\lambda}$, p. 22); Fulton, Young Tableaux §8.1.

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

theorem youngOperator_ssyt_ne_zero (L : YoungDiagram) (d : ℕ) (T : Cell L → Fin d)
    (hT : IsSSYT L d T) : ∃ w : Cell L → Fin d, youngOperator L d w T ≠ 0 := by sorry

end MixedCloning.Optimal
