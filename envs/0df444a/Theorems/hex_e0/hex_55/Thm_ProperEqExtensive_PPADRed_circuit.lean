-- Prove2me | Theorems.hex_e0.hex_55.Thm_ProperEqExtensive_PPADRed_circuit
-- name    : ProperEqExtensive.PPADRed.circuit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:56:52.022384+00:00
-- url     : https://prove2.me/theorems/e0550bb6-d007-5c45-822d-6f8fa16ab206
-- title:
--   Theorem 5.7 (2), circuit: a PL fixed-point circuit whose fixed points are ε̂-sequentially proper equilibria
-- statement:
--   There is a polynomial-time algorithm that maps every extensive-form game $\Gamma$ to a piecewise-linear arithmetic circuit $C : [0,1]^N \to [0,1]^N$ (gates $+,-,\max,\min$, multiplication by rational constants) such that, whenever $\Gamma$ is polymatrix, every fixed point $z = C(z)$ in the cube encodes, in coordinates $1, \dots, d$ ($d = \sum_i d_i$), a profile $x$ that is an $\hat\varepsilon$-sequentially proper equilibrium in the LP (4) convention:
--
--   $$
--   x_i \in X_i,\qquad x_i[\sigma] \ge (\hat\varepsilon/2)^{d_i},\qquad u_i^*(\sigma) < u_i^*(\sigma') \implies x_i[\sigma] \le \hat\varepsilon\, x_i[\sigma'],
--   $$
--
--   with $\hat\varepsilon = \hat\varepsilon(\Gamma) = 2^{-(|\langle\Gamma\rangle|+10)^6}$.
--
--   This is the circuit half of the PPAD membership in Theorem 5.7 (2): the PPAD instance whose exact fixed points are $\hat\varepsilon$-sequentially proper equilibria.
--
--   **Formalization Note** Polynomial time is in the sense of the mission's definitions (one-tape Turing machines, `CookPvsNP.PolyTimeComputable`).
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7 (2) with Lemma 5.4 and Theorem 5.2, pp. 13-15 (PDF pp. 15-17)

import Mathlib
import Definitions.hex_0f.hex_81.Def_ProperEqExtensive_PPADRed

namespace ProperEqExtensive.PPADRed

open ProperEqExtensive

theorem circuit :
    ∃ P : List Bool → List Bool, CookPvsNP.PolyTimeComputable P ∧
      ∀ Γ : EFG, Γ.IsPolymatrix → ∃ (C : Circuit) (N : ℕ), P Γ.enc = encNat N ++ encCircuit C ∧
        C.HasShape N N ∧ C.IsPL ∧ C.MapsCube N N ∧
        ∀ z : Fin N → ℝ, z ∈ cube N → C.toFun N z = z →
          Γ.IsEpsSeqProperEqFloor (ppadEps Γ) (Γ.unflat (Circuit.extend z)) := by sorry

end ProperEqExtensive.PPADRed
