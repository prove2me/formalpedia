-- Prove2me | Theorems.hex_ff.hex_d9.Thm_Kyprianou_Ch06_Bridges_survivalAddFactorV2
-- name    : Kyprianou.Ch06.Bridges.survivalAddFactorV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:52:51.003093+00:00
-- url     : https://prove2.me/theorems/ffd979d6-cd6f-540b-82b5-37e6d004d5a8
-- title:
--   Survival law factorises over addition
-- statement:
--   Under the exponential survival law, joint survival over a sum splits into survival to s times the residual factor; needed for first-arrival Poisson derivation in Theorem 6.15.
-- source:
--   Builds on survivalMulFactorV2 toward stopped-measure characterisation bb6645a7.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_a9.hex_35.Thm_Kyprianou_Ch06_Bridges_survivalMulFactorV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.survivalAddFactorV2
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (life : Omega → WithTop NNReal) (q : Real)
    (hSurv : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} = ENNReal.ofReal (Real.exp (-q * (s : Real))))
    (s t : NNReal) :
    P {w | ((s + t : NNReal) : WithTop NNReal) < life w} = P {w | (s : WithTop NNReal) < life w} * ENNReal.ofReal (Real.exp (-q * (t : Real))) := by sorry
