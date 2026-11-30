-- Prove2me | Theorems.hex_e4.hex_9e.Thm_NRR_PrimeConfigurationModel_continuous_smulBodyPointInterval
-- name    : NRR.PrimeConfigurationModel.continuous_smulBodyPointInterval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:27:05.929548+00:00
-- url     : https://prove2.me/theorems/e49ea583-daff-5d1d-86ea-c37f41597047
-- title:
--   Prime Configuration Model: continuous smul Body Point Interval
-- statement:
--   The Prime Configuration Model construction uses the continuous smul Body Point Interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ModelSites.lean#L79-L84
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ModelSites.lean#L79-L84

import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.continuous_smulBodyPointInterval
    (M : PrimeConfigurationModel hp) (g : PrimeSymmetry hp) :
    Continuous (M.smulBodyPointInterval (K := K) (A := A) g) := by sorry
