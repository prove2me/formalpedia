-- Prove2me | Theorems.hex_ee.hex_74.Thm_Kyprianou_Ch10_Round11_with_density_is_candidate_law_guarded
-- name    : Kyprianou.Ch10.Round11.with_density_is_candidate_law_guarded
-- status  : Open
-- author  : @pageman
-- created : 2026-12-06T17:07:05.489799+00:00
-- url     : https://prove2.me/theorems/ee74f3e3-4f89-5c89-847d-07b1de68be6d
-- title:
--   The with-density measure of the population Doob density, at a fixed time, under the standing hypotheses of Theorem 10.12
-- statement:
--   The identification step that Theorem 10.12 and Lemma 10.13 need, with the time fixed and with the standing hypotheses of Theorem 10.12 carried: the scaled population e^(rho s) Y_s is integrable and is a martingale with initial value x, which is what makes the Doob density have total mass one. The structure CSBPRaw carries neither an integrability clause nor a martingale clause, so the obligation has to state them. Two predecessors are superseded: the round-ten card quantified the time inside the tilted-measure clause while quantifying the candidate law outside it, and the first round-eleven card dropped these hypotheses.
-- source:
--   Kyprianou (2006), Chapter 10; guarded successor of the with-density step

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The with-density measure of the population Doob density, at a fixed time, is a
conditioned probability for the natural past filtration.

This is the identification step that Theorem 10.12 and Lemma 10.13 need, with the
time fixed: the Doob transform is taken at a given time, so the candidate law
carries the tilted measure at that time, and the candidate law is allowed to
depend on it.

The standing hypotheses of the source's Theorem 10.12 are carried here: the scaled
population e^(rho t) Y_t is integrable and is a martingale with initial value x,
which is exactly what makes the Doob density have total mass one. The formal
structure `CSBPRaw` carries neither, so the obligation has to state them.

The predecessor card quantified the time inside the tilted-measure clause while
the candidate law was existentially quantified outside it, which forced one tilted
measure to equal the density integral at every time at once. The card before that
stated the mass balance without the hypotheses that produce it. -/

theorem Kyprianou.Ch10.Round11.with_density_is_candidate_law_guarded :
    ∀ {Ω : Type*} [MeasurableSpace Ω]
      (Y : Kyprianou.Ch10.CSBPRaw Ω) (ρ : ℝ) (x s : Kyprianou.Ch10.Time),
      0 < x →
      Integrable (fun ω : Ω =>
        Real.exp (ρ * (s : ℝ)) * (Y.process s ω).toReal / (x : ℝ)) (Y.law x) →
      (∫ ω, Real.exp (ρ * (s : ℝ)) * (Y.process s ω).toReal ∂ Y.law x) = (x : ℝ) →
      ∃ C : Kyprianou.Ch10.Conditioning.CandidateLaw Ω,
        C.original = Y.law x ∧
        (∀ t : Kyprianou.Ch10.Time,
          C.filtration t = Kyprianou.Ch10.naturalPast Y t) ∧
        Kyprianou.Ch10.Conditioning.HasConditionedProbability C ∧
        (∀ A : Set Ω, MeasurableSet A →
          C.tilted A =
            ∫⁻ ω in A,
              Kyprianou.Ch10.StageDConditioning.populationDensity Y ρ x s ω ∂ Y.law x)
:= by
  sorry
