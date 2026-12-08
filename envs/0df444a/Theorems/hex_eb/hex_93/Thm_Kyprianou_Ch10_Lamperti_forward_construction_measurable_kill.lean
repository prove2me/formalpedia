-- Prove2me | Theorems.hex_eb.hex_93.Thm_Kyprianou_Ch10_Lamperti_forward_construction_measurable_kill
-- name    : Kyprianou.Ch10.Lamperti.forward_construction_measurable_kill
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T03:02:17.068003+00:00
-- url     : https://prove2.me/theorems/eb938d88-a1c7-53ab-9bbb-0a81b419fbd0
-- title:
--   Forward Lamperti construction with measurable killing time
-- statement:
--   Forward Lamperti construction under a repaired hypothesis set. Let $X$ be a spectrally positive L\'evy process with an independent killing time $\mathrm{kill}$ whose killed Laplace exponent is the branching mechanism $T$, exponentially killed at rate $T.\mathrm{killing}$, and assume in addition that $\mathrm{kill}$ is measurable. Then there is a raw continuous-state branching process $Y$ on the same space whose one-dimensional laws agree with those of $X$ and whose paths equal the Lamperti time change $\mathrm{lampertiForward}\, X\, \mathrm{kill}$ almost surely under each $X.\mathrm{law}\, x$ for $x > 0$. This is the construction half of the forward Lamperti theorem only: it does not assert the branching property, the path Markov property, cadlag paths, or the identified mechanism. It differs from the published forward child result_10_2_forward in exactly two clauses: the hypothesis $\mathrm{Measurable}\ \mathrm{kill}$ is added, and the four CSBP-property conjuncts are dropped. The added hypothesis is load-bearing: the published forward statement is false as stated, with a Vitali-selector countermodel whose killing time is non-measurable.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.2 (forward Lamperti); construction twin published as preparation in Ch10 Round 21 Lane 6. The published forward child Kyprianou.Ch10.Draft.result_10_2_forward (390ddda6) is FALSE as stated (Vitali countermodel); this twin repairs it by adding Measurable kill and restricting to the construction. See ~/workspace/ch10-branching/round21/lane6/FALSIFY.md.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

/-- Forward Lamperti CONSTRUCTION under the repaired hypothesis set
(result_10_2_forward with `Measurable kill` added, and the CSBP-property
conjuncts dropped): given a spectrally positive Lévy process with an
independent killing time whose killed Laplace exponent is T and which is
exponentially killed at rate T.killing, and with a MEASURABLE killing time,
there is a raw CSBP Y on the same space whose laws agree with X's and whose
paths equal lampertiForward X kill a.s. under each X.law x, x > 0.

Differs from 390ddda6 in exactly two clauses:
  (+) hypothesis `Measurable kill` added — the Vitali countermodel that
      falsifies 390ddda6 has non-measurable kill, so it is excluded here;
  (-) conclusion drops HasBranching, HasPathMarkov, HasCadlagPaths and
      HasIdentifiedMechanism — this node is the construction only, not the
      full forward Lamperti theorem. The full repair is scoped separately
      (FULL_REPAIR_SCOPE.md) and is NOT published here.
-/
theorem Kyprianou.Ch10.Lamperti.forward_construction_measurable_kill :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
        (kill : Ω → Kyprianou.Ch10.Mass)
        (T : Kyprianou.Ch10.Mechanism.Parameters),
        Kyprianou.Ch10.Levy.HasLevyLaw X →
        Kyprianou.Ch10.IndependentKilling X kill →
        Kyprianou.Ch10.HasKilledLaplaceExponent X kill T →
        (∀ x : Kyprianou.Ch10.Time, 0 < x →
          Kyprianou.Ch10.Killing.HasExponentialKilling
            (X.law (x : ℝ)) kill T.killing) →
        Measurable kill →
        ∃ Y : Kyprianou.Ch10.CSBPRaw Ω,
          (∀ x : Kyprianou.Ch10.Time, 0 < x → Y.law x = X.law (x : ℝ)) ∧
          (∀ x : Kyprianou.Ch10.Time, 0 < x →
            (∀ᵐ ω ∂ X.law (x : ℝ),
              ∀ t : Kyprianou.Ch10.Time,
                Y.process t ω = Kyprianou.Ch10.lampertiForward X kill ω t)) := by
  sorry
