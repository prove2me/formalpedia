-- Prove2me | Theorems.hex_ff.hex_b8.Thm_RobustTechReg_theorem2_undominated_finite_infsubsidy_v2
-- name    : RobustTechReg.theorem2_undominated_finite_infsubsidy_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:31:24.26946+00:00
-- url     : https://prove2.me/theorems/ffb8cc43-e430-5353-880d-1bc7d445f07e
-- title:
--   Theorem 2 (undominatedness, finite $L$): deviations with an infinite subsidy
-- statement:
--   Let $L$ be finite and $0<\mu_{0-}<1$. Let $\bar\ell$ be the principal's (largest, a.s. unique) optimal direct-experimentation stopping level and $\varphi^*$ the adaptive sandbox it induces. Then no adaptive mechanism $\varphi'\in\Phi$ that grants an infinite subsidy somewhere, i.e.
--
--   $$
--   P\bigl(\varphi'_s=-\infty\bigr)>0\quad\text{for some } G\text{-stopping level } s,
--   $$
--
--   dominates $\varphi^*$.
--
--   Together with `theorem2_undominated_finite_all_v2`, which treats mechanisms without infinite subsidies, this gives the first claim of Theorem 2 (the sandbox is undominated) for finite $L$ and non-degenerate priors.
-- source:
--   Koh--Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Section 3.2, Theorem 2 (p. 21), and Appendix A.5 (Proof of Theorem 2), "phi* is undominated", for mechanisms taking the value -infinity (cf. Lemma 3 and the remark after it, p. 55).

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem2_undominated_finite_infsubsidy_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) :
    ¬ ∃ φ, InPhi_v2 S φ ∧ ¬ NoInfSubsidy S φ ∧ Dominates S φ (sandbox ℓbar) := by sorry
end RobustTechReg
