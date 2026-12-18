-- Prove2me | Theorems.hex_fa.hex_b3.Thm_StochOptCoupling_corollary_5
-- name    : StochOptCoupling.corollary_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:15.599776+00:00
-- url     : https://prove2.me/theorems/fab31ead-22b1-52cf-9970-0c55d0f26b31
-- title:
--   Corollary 5 (corrected: (Φ(P), P) regular) — composition-closed constrained persuasion via the [−Φ(P)]-envelope
-- statement:
--   Let $\Omega$ be compact Polish and $X=\Delta(\Omega)$. Let $\mathcal P$ be a regular, composition-closed set of martingale kernels such that $\Phi(\mathcal P)$ admits continuous approximations from below. Let $f$ be bounded upper semicontinuous, $x$ the prior, and $\hat f$ the $[-\Phi(\mathcal P)]$-envelope of $f$. Then:
--
--   1. a feasible $\nu$ is constrained-optimal iff $\nu$ is concentrated on $\{y:f(y)=\hat f(y)\}$ and $\int f\,d\nu=\hat f(x)$;
--   2. the constrained value is $V^{\mathcal P}_f(\delta_x)=\hat f(x)$, and every constrained-optimal signal has value $\hat f(x)$;
--   3. the designer benefits from constrained signals, i.e. $V^{\mathcal P}_f(\delta_x)>f(x)$, iff $\hat f(x)>f(x)$.
--
--   Differences from the source:
--   - correction: Corollary 5 / Proposition 4 assume only P composition-closed (plus the section's regularity of P), and the proof applies Theorem 3 to the pair (Φ(P), P) → adds the premise that Φ(P) admits continuous approximations from below, i.e. (Φ(P), P) is a regular pair; reason: Theorem 3 needs a regular pair; Lemma 6(c) gives every other regularity property of Φ(P), but not this one, and the session could not show it is automatic; the cases excluded are composition-closed regular P whose Φ(P) is not approximable from below (no example is known)
--   - encoding: X = Δ(Ω) with its Borel σ-algebra → ProbabilityMeasure Ω with Mathlib's σ-algebra and the instance binder [BorelSpace (ProbabilityMeasure Ω)]; reason: Mathlib does not yet record that the evaluation σ-algebra on Δ(Ω) is the Borel σ-algebra of the weak topology; this holds for every Polish Ω, so the binder excludes no case
--   - encoding: equal barycenters (Pettis integral of the identity on Δ(Ω)), martingale kernels → ∫ x(A) µ(dx) = ∫ x(A) ν(dx) for every measurable A ⊆ Ω; ∫ y(A) P(dy|x) = x(A) for every x and A; reason: the Pettis integral of the identity is the measure A ↦ ∫ x(A) µ(dx)
--   - reading: supp(ν) ⊆ {y ∈ X : f(y) = f̂(y)} → f = f̂ ν-almost everywhere (ν concentrated on the contact set); reason: the contact set of a usc f with its usc envelope need not be closed, and the closed-support version can fail at its boundary
--   - reading: "for any f"; "the designer benefits" → f bounded upper semicontinuous; V^P_f(δ_x) > f(x); reason: the objective class of Section 2; the no-information value is f(x) since the identity kernel is in P
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Corollary 5, p. 29 (PDF 29)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_3b.hex_bf.Def_StochOptCoupling_BlackwellPairs
import Definitions.hex_17.hex_21.Def_StochOptCoupling_BayesPlausible
import Definitions.hex_40.hex_d0.Def_StochOptCoupling_ConstrainedDesign

open MeasureTheory ProbabilityTheory

namespace StochOptCoupling

/-- **Corollary 5** (arXiv:2603.11448v1, Corollary 5, p. 29; corrected: `(Φ(Ps), Ps)` regular). Let
`Ω` be compact Polish, `X = Δ(Ω)`, and `Ps` a regular, composition-closed set of martingale kernels
such that `Φ(Ps)` admits continuous approximations from below. Let `f` be bounded upper semicontinuous,
`x` the prior and `f̂` the `[-Φ(Ps)]`-envelope of `f`. Then a feasible `ν` is constrained-optimal iff
`ν` is concentrated on `{y : f(y) = f̂(y)}` and `∫ f dν = f̂(x)`; the constrained value is `f̂(x)`, as is
the value of every constrained-optimal signal; and the designer benefits from constrained signals iff
`f̂(x) > f(x)`. -/
theorem corollary_5 {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [BorelSpace (ProbabilityMeasure Ω)]
    (Ps : Set (Kernel (ProbabilityMeasure Ω) (ProbabilityMeasure Ω)))
    (hreg : IsRegularKernelSet Ps) (hmart : Ps ⊆ martingaleKernels) (hcomp : CompositionClosed Ps)
    (happrox : AdmitsContApproxBelow (Phi Ps))
    (f : ProbabilityMeasure Ω → ℝ) (hf : IsBddUSC f) (x : ProbabilityMeasure Ω) :
    (∀ ν, IsFeasibleSignal Ps x ν →
      (IsConstrainedOptimal Ps f x ν ↔
        (∀ᵐ y ∂(ν : Measure (ProbabilityMeasure Ω)), f y = hatEnvelope Ps f y) ∧
          ∫ y, f y ∂(ν : Measure (ProbabilityMeasure Ω)) = hatEnvelope Ps f x)) ∧
    constrValue Ps f x = hatEnvelope Ps f x ∧
    (∀ ν, IsConstrainedOptimal Ps f x ν →
      ∫ y, f y ∂(ν : Measure (ProbabilityMeasure Ω)) = hatEnvelope Ps f x) ∧
    (f x < constrValue Ps f x ↔ f x < hatEnvelope Ps f x) := by sorry

end StochOptCoupling
