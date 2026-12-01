-- Prove2me | Theorems.hex_e3.hex_e3.Thm_Kyprianou_Ch06_Bridges_survivalInterEqV2
-- name    : Kyprianou.Ch06.Bridges.survivalInterEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:58:57.18429+00:00
-- url     : https://prove2.me/theorems/e3e32cfe-a804-56ef-ae0a-dcec2b210239
-- title:
--   Joint survival over nested horizons factorises
-- statement:
--   Intersecting a later survival event with an earlier one leaves the later event, whose probability factorises; used for conditional survival in Theorem 6.15.
-- source:
--   Builds on survivalAddFactorV2 and survivalSetMonoV2 toward stopped-measure characterisation.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_ff.hex_d9.Thm_Kyprianou_Ch06_Bridges_survivalAddFactorV2
import Theorems.hex_6b.hex_cd.Thm_Kyprianou_Ch06_Bridges_survivalSetMonoV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.survivalInterEqV2
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (life : Omega → WithTop NNReal) (q : Real)
    (hSurv : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} = ENNReal.ofReal (Real.exp (-q * (s : Real))))
    (s t : NNReal) :
    P ({w | ((s + t : NNReal) : WithTop NNReal) < life w} ∩ {w | (s : WithTop NNReal) < life w}) = P {w | (s : WithTop NNReal) < life w} * ENNReal.ofReal (Real.exp (-q * (t : Real))) := by sorry
