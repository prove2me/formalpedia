-- Prove2me | Theorems.hex_f3.hex_97.Thm_Kyprianou_Ch05_karamataForwardFilter
-- name    : Kyprianou.Ch05.karamataForwardFilter
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:23:25.847743+00:00
-- url     : https://prove2.me/theorems/f3974c2f-27d4-5a4b-821a-388a2ae9f2c9
-- title:
--   Normalised Laplace limit gives cumulative limit under reciprocal scaling
-- statement:
--   Normalised Laplace limit gives cumulative limit under reciprocal scaling
-- source:
--   Kyprianou (2006), Theorem 5.13.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.karamataForwardFilter
    (U : Measure Real) (L : Real → Real) (rho : Real)
    (l l' : Filter Real) (hrho : 0 ≤ rho)
    (hs : U (Iio 0) = 0)
    (hfin : ∀ t : Real, 0 < t → positiveLaplace U t ≠ ⊤)
    (he : ∀ᶠ x in l, 0 < x)
    (hL : ∀ x : Real, 0 < x → 0 < L x)
    (hscale : ∀ t : Real, 0 < t → Tendsto (fun x : Real => t/x) l l')
    (hslow : ∀ t : Real, 0 < t → Tendsto (fun x : Real => L (t*x)/L x) l (nhds 1))
    (h : Tendsto (fun theta : Real => (positiveLaplace U theta).toReal /
      (theta^(-rho)*L (1/theta))) l' (nhds 1)) :
    Tendsto (fun x : Real => (cumulativePotential U x).toReal /
      (x^rho*L x/Real.Gamma (1+rho))) l (nhds 1) := by sorry
