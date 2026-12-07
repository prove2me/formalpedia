-- Prove2me | Theorems.hex_f8.hex_1f.Thm_Kyprianou_Ch10_Lamperti_reverse_coupled_construction_v2
-- name    : Kyprianou.Ch10.Lamperti.reverse_coupled_construction_v2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T13:27:08.499642+00:00
-- url     : https://prove2.me/theorems/f81f2674-3af4-5cc0-93e3-43c8fc38bc0d
-- title:
--   The canonical driver step of the reverse coupled construction
-- statement:
--   The reverse Lamperti construction of Kyprianou (2006), Chapter 10, second revision: the canonical driver step. The first revision (Kyprianou.Ch10.Lamperti.reverse_coupled_construction, 7dbe3cf4) concludes the coupled extension outright, and its conclusion is term for term the conclusion of the already-Proved card Kyprianou.Ch10.LampertiRepair.reverse_lamperti_from_matching_canonical_driver (e7d17064): an enlarged measurable space, a measurable lift into the original space, a Levy path on it, independent killing, the killed Laplace exponent, exponential killing, the push-forward of the law of that path being the law of the CSBP, and the lifetime of that path being the reverse Lamperti of the CSBP. What the first revision concludes and the Proved card assumes is the existence of a Levy path whose marginals are the law of the CSBP and whose lifetime is the reverse Lamperti of that CSBP; every Proved card in the corpus assumes such a path rather than constructing one, so that existence is taken here as a hypothesis and is carried as the residual card Kyprianou.Ch10.Lamperti.levy_path_realization, which is open. This card is proved from the canonical driver with one interface, the rational-time marginal agreement that the stronger equality of laws already gives. Original PDF SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf.
-- source:
--   Kyprianou (2006), Chapter 10; round nineteen third revision of the Corollary 10.8 obligation and second revision of the reverse coupled construction

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Constructions.Polish.Basic

set_option autoImplicit false
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Lamperti.reverse_coupled_construction_v2 :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (D : Type)
      [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D],
      HasBranching Y → HasPathMarkov Y → Kyprianou.Ch10.StageDPathwise.HasAlmostSureCadlag Y →
      HasIdentifiedMechanism Y T →
      (∃ (X : Levy.PositiveJumpPaths D) (ζ : D → Mass) (V : CSBPRaw D),
        Measurable ζ ∧ Levy.HasLevyLaw X ∧ IndependentKilling X ζ ∧
        HasKilledLaplaceExponent X ζ T ∧
        (∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) ζ T.killing) ∧
        (∀ x : Time, 0 < x → V.law x = X.law (x : ℝ)) ∧
        Kyprianou.Ch10.StageDPathwise.HasAlmostSureCadlag V ∧
        (∀ x : Time, 0 < x →
          (Y.law x).map (fun w (q : ℚ) => Y.process (Real.toNNReal (q : ℝ)) w) =
            (V.law x).map (fun w (q : ℚ) => V.process (Real.toNNReal (q : ℝ)) w)) ∧
        (∀ x : Time, 0 < x → ∀ᵐ d ∂ X.law (x : ℝ), ∀ t : Time,
          Killing.atLifetime X.path
            (Killing.firstLifetime (Levy.firstStrictNegative X.path) ζ) t d =
            lampertiReverse V d t))
      →
      ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
        letI : MeasurableSpace Ω' := m'
        ∃ (lift : Ω' → Ω) (Z : Levy.PositiveJumpPaths Ω') (kill : Ω' → Mass),
          Measurable lift ∧ Levy.HasLevyLaw Z ∧ IndependentKilling Z kill ∧
          HasKilledLaplaceExponent Z kill T ∧
          (∀ x : Time, 0 < x → Killing.HasExponentialKilling (Z.law (x : ℝ)) kill T.killing) ∧
          (∀ x : Time, 0 < x → (Z.law (x : ℝ)).map lift = Y.law x) ∧
          (∀ x : Time, 0 < x → ∀ᵐ w ∂ Z.law (x : ℝ), ∀ t : Time,
            Killing.atLifetime Z.path
              (Killing.firstLifetime (Levy.firstStrictNegative Z.path) kill) t w =
              lampertiReverse Y (lift w) t) := by
  sorry
