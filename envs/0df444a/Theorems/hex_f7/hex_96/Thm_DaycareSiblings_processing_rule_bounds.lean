-- Prove2me | Theorems.hex_f7.hex_96.Thm_DaycareSiblings_processing_rule_bounds
-- name    : DaycareSiblings.processing_rule_bounds
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:27.046837+00:00
-- url     : https://prove2.me/theorems/f7965b28-5b82-5285-8788-6c37693ac333
-- title:
--   Section 6.2 — the reported processing rule bounds the probability that joint non-assignment beats a split assignment (corrected: lower bound excludes (D̄(c), D̄(c′)) = (d, d′) with d, d′ licensed)
-- statement:
--   Let probabilities be taken under the law given the observed household and facility characteristics. A two-child family $f$ with children $c,c'$ has utilities of equation (1), with $\nu_f\sim N(0,I_2)$, i.i.d. unit-scale Type I extreme-value tuple shocks independent of $\nu_f$, and $u_{f,(\emptyset,\emptyset)}=u_{f,(\bar D(c),\bar D(c'))}$. Its random reports are ROLs $L_c,L_{c'}$ and a processing rule with joint indicator $j_f$. Suppose Assumption 2 holds at every outcome, and let $d\ne d'$. Then:
--   - **(lower bound)** if $(\bar D(c),\bar D(c'))\ne(d,d')$ or one of $d,d'$ is not licensed, $\Pr(j_f=1,\ d\in L_c,\ d,d'\in L_{c'})\le\Pr(u_{f,(\emptyset,\emptyset)}>u_{f,(d,d')})=p^{dd'}_{\Gamma,f}$;
--   - **(upper bound)** $p^{dd'}_{\Gamma,f}\le 1-\Pr(j_f=0,\ d\in L_c,\ d,d'\in L_{c'})$.
--
--   Differences from the source:
--   - correction: the lower bound for all d ≠ d′ → the lower bound under (D̄(c), D̄(c′)) ≠ (d, d′) or d ∉ 𝒟^I or d′ ∉ 𝒟^I; the upper bound unconditionally; reason: if both children currently attend the licensed facilities d and d′ then u_{f,(∅,∅)} ≡ u_{f,(d,d′)}, so p^{dd′}_{Γ,f} = 0 while the report event can have probability one (L_c = (d), L_{c′} = (d, d′), joint rule; DISPROOF.md §2); otherwise either the two tuples have independent continuous shocks, ties are null and Assumption 2's weak inequality gives the strict one almost surely, or an unlicensed d or d′ cannot appear on an ROL and the report event is empty; so exactly the counterexample cases are excluded
--   - reading: probabilities conditional on observed household and facility characteristics → an arbitrary probability measure P (the conditional law), under which ν_f ∼ N(0, I₂) and, where used, the tuple shocks are i.i.d. standard Gumbel and independent of ν_f; reason: each conditional law given the observables is such a probability measure, and the model's distributional assumptions hold under it
--   - generalization: parameters ϑ under the paper's normalizations (α_0 = 0, pooled age effects for ages four and five, common α_d within kindergartens and within nonlicensed daycares) → arbitrary real parameters (Params D k, any number k of household covariates); reason: the bounds hold for every parameter value; the normalized parameters are a special case
--   - reading: Assumption 2 holds → ∀ ω, Assumption2 (u_f at ω) (D̄(c), D̄(c′)) (L_c ω) (L_{c′} ω) (m_f ω), with c = child₁ receiving d; reason: the assumption restricts every realization of reports and utilities; the children are labelled as in the displayed bound
--   - encoding: reports L_c, L_{c′}, m_f as random variables → measurable maps into List D (discrete σ-algebra) and ProcessingRule, with every realized L a valid ROL (distinct licensed facilities, length ≤ 10); reason: this is what a random report is; ROL validity is the paper's definition of an ROL (p. 16, p. 38)
-- source:
--   Kuno, Moriwaki, Takenami, Daycare Matching with Siblings: Social Implementation and Welfare Evaluation, arXiv:2604.13597v4, Sibling-processing-rule bounds (Section 6.2), p. 20

import Mathlib
import Definitions.hex_6d.hex_2e.Def_DaycareSiblings_RandomUtility
import Definitions.hex_df.hex_8c.Def_DaycareSiblings_UtilityModel
import Definitions.hex_a5.hex_14.Def_DaycareSiblings_Reports

/-!
# Sibling-processing-rule bounds (Section 6.2)

Kuno, Moriwaki and Takenami, arXiv:2604.13597v4, Sibling-processing-rule bounds (Section 6.2),
p. 20 (PDF 21): "Throughout this subsection, probabilities are conditional on observed household and
facility characteristics […]. Define `p^{dd′}_{Γ,f}(ϑ) = Pr_ϑ(u_{f,(∅,∅)} > u_{f,(d,d′)})`.
Assumption 2 implies
`Pr(j_f = 1, d ∈ L_c, d, d′ ∈ L_{c′}) ≤ p^{dd′}_{Γ,f}(ϑ) ≤ 1 − Pr(j_f = 0, d ∈ L_c, d, d′ ∈ L_{c′})`."
-/

open MeasureTheory ProbabilityTheory

namespace DaycareSiblings

/-- **Sibling-processing-rule bounds** (Section 6.2, p. 20).

`P` is the law given the observed household and facility characteristics. A two-child family with
children `c = child₁`, `c′ = child₂` has utilities of equation (1),
`u_{f,(d,d′)} = V_{f,(d,d′)}(ν_f) + ε_{f,(d,d′)}`, with `ν_f ∼ N(0, I₂)`, i.i.d. standard Gumbel tuple
shocks independent of `ν_f`, and `u_{f,(∅,∅)} = u_{f,(D̄(c),D̄(c′))}`. The reports are random: ROLs
`L_c, L_{c′}` and the processing rule `m_f` (with `j_f` its joint indicator). If Assumption 2 holds at
every outcome, then for facilities `d ≠ d′`
* (lower bound) `Pr(j_f = 1, d ∈ L_c, d, d′ ∈ L_{c′}) ≤ Pr(u_{f,(∅,∅)} > u_{f,(d,d′)})`, provided
  `(D̄(c), D̄(c′)) ≠ (d, d′)` or one of `d, d′` is not licensed (correction: if
  `(D̄(c), D̄(c′)) = (d, d′)` with `d, d′` licensed, then `u_{f,(∅,∅)} ≡ u_{f,(d,d′)}`, `p = 0`, and the
  report event can have probability one);
* (upper bound) `Pr(u_{f,(∅,∅)} > u_{f,(d,d′)}) ≤ 1 − Pr(j_f = 0, d ∈ L_c, d, d′ ∈ L_{c′})`. -/
theorem processing_rule_bounds {Ω D : Type*} [MeasurableSpace Ω] [Fintype D] [DecidableEq D]
    {k : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Params D k) (E : Environment D) (fam : TwoChildFamily D k E) (licensed : Set D)
    (ν : Ω → Fin 2 → ℝ) (hνmeas : Measurable ν) (hνlaw : P.map ν = stdNormal2)
    (ε : D × D → Ω → ℝ) (hε : IsIIDStdGumbel P ε)
    (hνε : IndepFun ν (fun ω δ => ε δ ω) P)
    (L₁ L₂ : Ω → List D) (m : Ω → ProcessingRule)
    (hL₁ : @Measurable Ω (List D) _ ⊤ L₁) (hL₂ : @Measurable Ω (List D) _ ⊤ L₂)
    (hm : Measurable m)
    (hROL : ∀ ω, IsROL licensed (L₁ ω) ∧ IsROL licensed (L₂ ω))
    (hA2 : ∀ ω, Assumption2 (familyUtility2 θ E fam (ν ω) (fun δ => ε δ ω))
      (fam.child₁.current, fam.child₂.current) (L₁ ω) (L₂ ω) (m ω))
    (d d' : D) (hdd' : d ≠ d') :
    (((fam.child₁.current, fam.child₂.current) ≠ (d, d') ∨ d ∉ licensed ∨ d' ∉ licensed) →
      P {ω | jointIndicator (m ω) = 1 ∧ d ∈ L₁ ω ∧ d ∈ L₂ ω ∧ d' ∈ L₂ ω} ≤
        P {ω | familyUtility2 θ E fam (ν ω) (fun δ => ε δ ω) (d, d') <
          familyUtility2 θ E fam (ν ω) (fun δ => ε δ ω) (fam.child₁.current, fam.child₂.current)}) ∧
    P {ω | familyUtility2 θ E fam (ν ω) (fun δ => ε δ ω) (d, d') <
        familyUtility2 θ E fam (ν ω) (fun δ => ε δ ω) (fam.child₁.current, fam.child₂.current)} ≤
      1 - P {ω | jointIndicator (m ω) = 0 ∧ d ∈ L₁ ω ∧ d ∈ L₂ ω ∧ d' ∈ L₂ ω} := by sorry

end DaycareSiblings
