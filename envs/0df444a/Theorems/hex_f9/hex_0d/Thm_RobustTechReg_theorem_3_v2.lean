-- Prove2me | Theorems.hex_f9.hex_0d.Thm_RobustTechReg_theorem_3_v2
-- name    : RobustTechReg.theorem_3_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:51:18.308844+00:00
-- url     : https://prove2.me/theorems/f90d6b70-04ce-527e-9c6e-8656813aba69
-- title:
--   Theorem 3 (Time-consistency) — $\varphi^*$ is time-consistent; on a finite $\mathcal L$ it is the only time-consistent dually-robust mechanism
-- statement:
--   **Theorem 3 (Time-consistency).** The adaptive sandbox $\varphi^*$ is time-consistent. If the technology space $\mathcal L$ is finite, then $\varphi^*$ is the only time-consistent and dually-robust mechanism: if moreover both states have positive prior probability ($0<\mu_{0-}<1$) and $\mathcal L$ has at least two levels, every time-consistent dually-robust mechanism without infinite subsidies ($\varphi_s>-\infty$ almost surely at every $\mathcal G$-stopping level $s$) is equivalent to $\varphi^*$. Here $\Phi$ is the set of adaptive mechanisms (conditions (i)–(iii) of §2.4, progressively measurable) for which the agent's problem (O) has a largest solution $\ell^*(\varphi,\mathcal F,U)$ for every $(\mathcal F,U)\in\mathfrak F\times\mathcal U$, and (L), (D) and dominance are taken over this $\Phi$. Time-consistency is tested against deviations $\varphi'\in\Phi$ whose continuation problems $\sup_{s\ge h}E[U_{\varphi'}(\mu_s,s)]$ also have largest solutions.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - correction: Φ is the set of processes satisfying (i)–(iii) of §2.4, and ℓ*(φ,F,U) exists for every φ ∈ Φ (footnote 26, Online Appendix VI.1) → Φ is the set of progressively measurable processes satisfying (i)–(iii) for which the agent's problem (O) has a largest solution for every (F,U) (InPhi_v2); reason: the existence claim fails for some processes satisfying (i)–(iii), e.g. an infinite subsidy at a level that is not the last non-prohibited one, where every stopping level reaching it with positive probability is optimal; for mechanisms in the restricted class the largest solution is the one the paper refers to, and the convention used for the remaining mechanisms (payoff 0) no longer enters the statement
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - reading: "to ease exposition, we will assume ℓ̄ is the unique solution" (§3, p. 16) → hypothesis UniquePrincipalOpt S; reason: the standing assumption of §3, used in the proof of this result
--   - reading: "φ* is the only time-consistent and dually-robust mechanism" → every such mechanism is equivalent to φ* (EquivMech); reason: the proof (p. 72) concludes that φ is constant up to ℓ̄ and hence "equivalent to our adaptive sandbox"
--   - correction: time-consistency against every φ' satisfying (i)–(iii) → against deviations in Φ (InPhi_v2) whose continuation problems have a largest solution (TimeConsistent_v2); reason: for other deviations the agent's continuation response is undefined in the paper and was set to 'stop at h' by convention, which lets a deviation force the agent to stop and conditionally dominate any mechanism
--   - correction: uniqueness for every finite L → stated for 0 < µ_{0−} < 1, at least two levels, and mechanisms with φ_s > −∞; reason: with a single level or a known state all mechanisms in Φ that do not prohibit everything yield the same payoff, so non-equivalent mechanisms are time-consistent and dually-robust; a floor at ℓ̄ combined with the limit reproduces the stopping levels of φ*. The paper restricts attention to φ_s > −∞ after Lemma 3 (Appendix A.4). Excluded: degenerate problems and mechanisms with infinite subsidies
--
--   **Formalization Note.** This statement supersedes `RobustTechReg.theorem_3`, which was disproved because deviations (and competitors in (D)) with an ill-posed agent problem were admitted and evaluated by convention.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Theorem 3, p. 25

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Theorem 3 (Time-consistency)** (arXiv:2408.17398v2, Theorem 3, p. 25). The adaptive sandbox
`φ*` is time-consistent. If the technology space `L` is finite, then `φ*` is the only time-consistent
and dually-robust mechanism: every time-consistent dually-robust mechanism is equivalent to `φ*`.

**Formalization Note** Uniqueness is up to equivalence (`EquivMech`, §2.4), the sense in which the
proof (p. 72) concludes. `ℓ̄` is the a.s. unique direct-experimentation solution (p. 16).

`Φ` is the class `InPhi_v2` (conditions (i)–(iii) of §2.4, progressive measurability, and existence
of the largest solution of (O) for every `(F, U)`), and time-consistency is `TimeConsistent_v2`:
deviations range over mechanisms of `Φ` whose continuation problems also have largest solutions.
The uniqueness claim is stated for a non-degenerate problem — both states have positive prior
probability and `L` has at least two levels — and for mechanisms without infinite subsidies
(`φ_s > −∞`, the class the proofs focus on after Lemma 3). In a degenerate problem (a single
level, or a known state) every mechanism yields the same payoff, and a floor at `ℓ̄` combined
with the limit reproduces the sandbox payoffs. This supersedes `RobustTechReg.theorem_3`. -/
theorem theorem_3_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) :
    TimeConsistent_v2 S (sandbox ℓbar) ∧
      (L.carrier.Finite → 0 < M.prior → M.prior < 1 → ((L.bot : L.Lvl) : ℝ) < L.top →
        ∀ φ, SolvesD_v2 S φ → NoInfSubsidy S φ → TimeConsistent_v2 S φ →
          EquivMech S φ (sandbox ℓbar)) := by sorry

end RobustTechReg
