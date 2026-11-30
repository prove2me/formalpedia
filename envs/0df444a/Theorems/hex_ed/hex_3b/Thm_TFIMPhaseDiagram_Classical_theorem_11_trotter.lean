-- Prove2me | Theorems.hex_ed.hex_3b.Thm_TFIMPhaseDiagram_Classical_theorem_11_trotter
-- name    : TFIMPhaseDiagram.Classical.theorem_11_trotter
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:48:05.834549+00:00
-- url     : https://prove2.me/theorems/ed3b2eeb-63a8-44ca-b899-ee1d8f7245b6
-- title:
--   Theorem 11 (Trotter reduction): Trotterized targets approximate the quantum targets
-- statement:
--   Let $n\ge1$, let $J$ be symmetric, let $h,\eta\in\mathbb R^n$ be arbitrary signed fields, and let $\epsilon\in(0,1)$. Let $M\ge3$ be a Trotter mesh satisfying
--
--   1. the mesh condition of Proposition 9 at accuracy $\epsilon/4$ for the fields $|\eta|$;
--   2. the mesh condition of Proposition 10 at accuracy $\epsilon/2$.
--
--   Then every value that is a good $\epsilon/2$-approximation of the Trotterized target of a query is a good $\epsilon$-approximation of the true target. Concretely:
--
--   1. if $\widehat Z=e^{\pm\epsilon/2}\operatorname{Tr}(Q_M)$, then $\widehat Z=e^{\pm\epsilon}\operatorname{Tr}e^H$;
--   2. if $\widehat\theta=e^{\pm\epsilon/2}\operatorname{Tr}(X_SQ_M)/\operatorname{Tr}(Q_M)$, then $\widehat\theta=e^{\pm\epsilon}\operatorname{Tr}(X_S\rho)$;
--   3. if $|\widehat o-\operatorname{Tr}(OQ_M)/\operatorname{Tr}(Q_M)|\le\epsilon/2$, then $|\widehat o-\operatorname{Tr}(O\rho)|\le\epsilon$.
--
--   Here $H=\frac12\sum_{ij}J_{ij}Z_iZ_j+\sum_ih_iZ_i+\sum_i\eta_iX_i$ and $\rho=e^H/\operatorname{Tr}e^H$.
--
--   This is the Trotter-reduction step in the proof of Theorem 11. Conjugating by the product of $Z_i$ over the sites with $\eta_i<0$ makes all transverse fields nonnegative, after which Propositions 8, 9 and 10 apply.
-- source:
--   Thuy-Duong (June) Vuong, A computational phase diagram for the transverse field Ising model, STOC 2027 submission #739 (October 2026), canonical source.pdf SHA256 02138c3ee0da2e11c9830e41e823dc009b55592cecb60f77602c2a404f2ecfc7, printed pp.9–10 = PDF pp.9–10, proof of Theorem 11 (sign conjugation; 'By Proposition 9 and the choice of M ... = exp(±ε/8)'; part 3 via Proposition 10)

import Definitions.hex_fc.hex_0a.Def_TFIMPhaseDiagram_Classical_traceSetup
import Definitions.hex_2c.hex_d1.Def_TFIMPhaseDiagram_Classical_trotterTarget

set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace TFIMPhaseDiagram.Classical
/-- Theorem 11 proof, p.10: Trotter mesh reduction (Props. 8, 9, 10) with sign conjugation. -/
theorem theorem_11_trotter {n : ℕ} (hn : 0 < n) (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsSymm)
    (h η : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1) (M : ℕ) (hM : 3 ≤ M)
    (h9 : (M : ℝ) ≥ trotterConstant J h * ((trotterConstant J h + 1) * n + 2 * ∑ i, |η i|) / (ε / 4))
    (h10 : (M : ℝ) ≥ 15 * max ((n : ℝ) * (rowNorm J + maxField h + maxField η) / (ε / 2))
      (Real.sqrt (((n : ℝ) * (rowNorm J + maxField h + maxField η)) ^ 3 / (ε / 2))))
    (q : Query n) (out : ℂ) (hout : GoodOutput (ε / 2) q out (trotterTarget J h η M q)) :
    GoodOutput ε q out (target J h η q) := by sorry
end TFIMPhaseDiagram.Classical
