-- Prove2me | Theorems.hex_e4.hex_f5.Thm_ProperEqExtensive_PPADRed_circ_poly
-- name    : ProperEqExtensive.PPADRed.circ_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:26:55.397617+00:00
-- url     : https://prove2.me/theorems/e4f5058e-4ca5-5cc1-a070-b027c4256e27
-- title:
--   PPAD circuit is polynomial-time constructible
-- statement:
--   The map sending the code $\langle\Gamma\rangle$ of an extensive-form game to the code of the pair $(N, C_\Gamma)$ is polynomial-time computable. Here $N=1+d$, $d=\sum_i m_i$ is the total number of sequences, and $C_\Gamma$ is the PPAD circuit `gen` of the definition ProperEqExtensive_PPADRed_Circ. That is, there is a polynomial-time computable $P$ with
--   $$P(\langle\Gamma\rangle)=\langle N\rangle\,\langle C_\Gamma\rangle\quad\text{for every game }\Gamma.$$
--
--   This is the algorithmic half of the PPAD membership in Theorem 5.7. The circuit has $O(m_i^3+m_i k_i+m_i\cdot|\text{terms}|\cdot n)$ gates per player, and its rational constants have bit length polynomial in $|\langle\Gamma\rangle|$.
-- source:
--   arXiv:2602.10096v1, Section 5, Theorem 5.7 (PPAD membership of polymatrix games), LP (4) p. 10

import Mathlib
import Definitions.hex_ff.hex_2d.Def_ProperEqExtensive_PPADRed_Circ

namespace ProperEqExtensive.PPADRed

open ProperEqExtensive

theorem circ_poly : ∃ P : List Bool → List Bool, CookPvsNP.PolyTimeComputable P ∧
    ∀ Γ : EFG, P Γ.enc = encNat (1 + Γ.dim) ++ encCircuit (gen Γ) := by sorry

end ProperEqExtensive.PPADRed
