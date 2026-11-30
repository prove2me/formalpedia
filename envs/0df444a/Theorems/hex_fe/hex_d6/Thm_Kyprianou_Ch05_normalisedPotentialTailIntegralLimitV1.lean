-- Prove2me | Theorems.hex_fe.hex_d6.Thm_Kyprianou_Ch05_normalisedPotentialTailIntegralLimitV1
-- name    : Kyprianou.Ch05.normalisedPotentialTailIntegralLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:39:55.46925+00:00
-- url     : https://prove2.me/theorems/fed67f8c-1e9c-4a13-9caa-8682b88d5daa
-- title:
--   Normalised potential-tail integrals converge to their Gamma reference integrals
-- statement:
--   Normalised potential-tail integrals converge to their Gamma reference integrals
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.normalisedPotentialTailIntegralLimitV1 (U Pi : Measure Real) (k : Real → Real) (l : Filter Real) [l.IsCountablyGenerated]
    (alpha a b c : Real) (ha : 0 < alpha) (hα : alpha < 1)
    (hA : 0 < a) (hB : 0 < b) (hbc : b < c) (hc : c < 1)
    (hp : ∀ᶠ x in l, 0 < x ∧ 0 < k x)
    (hfin : ∀ t : Real, 0 < t → positiveLaplace U t < ⊤)
    (hPi : (∫⁻ z in Ioi (0 : Real), ENNReal.ofReal (min 1 z) ∂Pi) < ⊤)
    (hCum : ∀ r : Real, 0 < r → Tendsto
      (fun x => (U (Icc 0 (r*x))).toReal*k x) l
      (nhds (r^alpha/Real.Gamma (1+alpha))))
    (hTail : ∀ r : Real, 0 < r → Tendsto
      (fun x => (Pi (Ioi (r*x))).toReal/k x) l
      (nhds (r^(-alpha)/Real.Gamma (1-alpha)))) :
    Tendsto (fun x => ∫ z in Ioc (1-c) (1-b), (Pi (Ioi ((1+a-z)*x))).toReal/k x
        ∂(ENNReal.ofReal (k x) • Measure.map (fun v : Real => v/x) U)) l
      (nhds (∫ z in Ioc (1-c) (1-b), (1+a-z)^(-alpha)/Real.Gamma (1-alpha) ∂((volume.restrict (Ioi (0 : Real))).withDensity
      (fun z : Real => ENNReal.ofReal (z^(alpha-1)/Real.Gamma alpha))))) := by sorry
