-- Prove2me | Theorems.hex_e7.hex_d1.Thm_Kyprianou_Ch10_LampertiRepair_reverse_lamperti_from_matching_canonical_driver
-- name    : Kyprianou.Ch10.LampertiRepair.reverse_lamperti_from_matching_canonical_driver
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T03:48:03.405519+00:00
-- url     : https://prove2.me/theorems/e7d17064-4b99-5aa8-89b6-dd942d32fc86
-- title:
--   A matching canonical driver gives the exact reverse Lamperti coupling on an enlargement
-- statement:
--   Match both probabilities on the countable population observations, then lift the driver and the independent killing. Right continuity preserves the entire path and hence its occupation inverse on the enlarged space.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

open Filter MeasureTheory ProbabilityTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.reverse_lamperti_from_matching_canonical_driver
    {Ω D : Type} [m : MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    (Y : CSBPRaw Ω) (hY : StageDPathwise.HasAlmostSureCadlag Y)
    (X : Levy.PositiveJumpPaths D) (ζ : D → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hI : IndependentKilling X ζ) (hE : HasKilledLaplaceExponent X ζ T)
    (hK : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) ζ T.killing)
    (V : CSBPRaw D) (hV : StageDPathwise.HasAlmostSureCadlag V)
    (hVL : ∀ x : Time, 0 < x → V.law x = X.law (x : ℝ))
    (hSame : ∀ x : Time, 0 < x →
      (Y.law x).map (fun w (q : ℚ) => Y.process (Real.toNNReal (q : ℝ)) w) =
        (V.law x).map (fun w (q : ℚ) => V.process (Real.toNNReal (q : ℝ)) w))
    (hInverse : ∀ x : Time, 0 < x →
      ∀ᵐ d ∂X.law (x : ℝ), ∀ t : Time,
        Killing.atLifetime X.path
          (Killing.firstLifetime (Levy.firstStrictNegative X.path) ζ) t d =
            lampertiReverse V d t) :
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ (lift : Ω' → Ω) (Z : Levy.PositiveJumpPaths Ω') (kill : Ω' → Mass),
        Measurable lift ∧ Levy.HasLevyLaw Z ∧ IndependentKilling Z kill ∧
        HasKilledLaplaceExponent Z kill T ∧
        (∀ x : Time, 0 < x → Killing.HasExponentialKilling (Z.law (x : ℝ)) kill T.killing) ∧
        (∀ x : Time, 0 < x → (Z.law (x : ℝ)).map lift = Y.law x) ∧
        (∀ x : Time, 0 < x → ∀ᵐ w ∂Z.law (x : ℝ), ∀ t : Time,
          Killing.atLifetime Z.path
            (Killing.firstLifetime (Levy.firstStrictNegative Z.path) kill) t w =
              lampertiReverse Y (lift w) t) := by sorry
