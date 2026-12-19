-- Prove2me | Theorems.hex_eb.hex_f9.Thm_RobustTechReg_corollary1_limit_infinite_v2
-- name    : RobustTechReg.corollary1_limit_infinite_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:56:25.397487+00:00
-- url     : https://prove2.me/theorems/ebf9c4c2-7df9-5deb-807b-1cf62362ea99
-- title:
--   Corollary 1 (hard limit), infinite $\mathcal L$
-- statement:
--   This is the hard-limit part of Corollary 1 of the source for an infinite (continuous) technology space.
--
--   Let $\mathcal L$ be infinite, and let $0<\mu_{0-}<1$. Let $\bar\ell$ be the latest solution of the principal's optimal stopping problem, and assume the principal's optimal stopping level is unique. Every dually-robust mechanism $\varphi$ without infinite subsidies prohibits all levels beyond $\bar\ell$, path by path:
--
--   $$
--   P\big(\varphi_l=+\infty\ \text{for every } l>\bar\ell\big)=1 .
--   $$
--
--   Together with the [finite case](p2m:theorem/e64d6cf8-7786-55bb-ac87-2227511f4561), this gives [Corollary 1 for every technology space](p2m:theorem/2f9b69ce-a3f7-5533-b420-a0646a232934).
--
--   **Formalization Note** The source passes from $\mathcal G$-stopping levels to all levels through the début $\hat\ell=\inf\{l>\bar\ell:\varphi_l<+\infty\}\wedge L$. For an uncountable $\mathcal L$ the début is a stopping level only for a complete filtration, which $\mathcal G$ is not assumed to be.
-- source:
--   Koh–Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.4, p. 58, Corollary 1

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem corollary1_limit_infinite_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hinf : ¬ L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ) :
    ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤ := by sorry
end RobustTechReg
