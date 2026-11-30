-- Prove2me | Theorems.hex_e1.hex_23.Thm_NetworkEquilibriumCLS_LinearNash_phi_encode_poly
-- name    : NetworkEquilibriumCLS.LinearNash.phi_encode_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:22:44.081151+00:00
-- url     : https://prove2.me/theorems/e123f712-6cdb-4639-8d90-97f5f1af49e0
-- title:
--   Polynomial-time construction of the bilinear instance $\Phi$
-- statement:
--   Let $f_B$ be any map on binary strings computable in polynomial time on Cook's one-tape machines. Then there is a polynomial-time map $F$ such that for every rational quadratic $p$ and every integer bilinear polynomial $h$,
--   $$f_B(\operatorname{enc}(p))=\operatorname{enc}(h)\quad\Longrightarrow\quad F(\operatorname{enc}(p))=\operatorname{enc}(\Phi_{p,h}),$$
--   where $\Phi_{p,h}$ (`phiQuadratic p h`) is the bilinear quadratic of Section 4.1.
--
--   $F$ runs $f_B$ to obtain the Boolean instance $h$ of Lemma 3.2, parses $p$ and $h$, computes $\lambda$, $W$, $\tau=1/(4mW)$ and writes all $n^2(2m+2)^2$ rational entries and $n(2m+2)$ linear coefficients of $\Phi$. This is the instance map of Theorem 4.5 ("the output has polynomial encoding length").
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 4.1 and proof of Theorem 4.5 (p.14)

import Mathlib
import Definitions.hex_3e.hex_d2.Def_NetworkEquilibriumCLS_LinearNash_BilinearPotential
import Definitions.hex_37.hex_c6.Def_NetworkEquilibriumCLS_LinearNash_Encoding

namespace NetworkEquilibriumCLS.LinearNash

theorem phi_encode_poly : ∀ fB : List Bool → List Bool, PolyTime fB →
    ∃ F : List Bool → List Bool, PolyTime F ∧
      ∀ (m : ℕ) (p : Quadratic m) (n : ℕ) (h : BooleanPolynomial n),
        fB (encQuadratic p) = encBoolean h → F (encQuadratic p) = encQuadratic (phiQuadratic p h) := by sorry

end NetworkEquilibriumCLS.LinearNash
