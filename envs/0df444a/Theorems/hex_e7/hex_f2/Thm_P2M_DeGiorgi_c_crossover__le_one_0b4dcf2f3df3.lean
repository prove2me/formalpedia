-- Prove2me | Theorems.hex_e7.hex_f2.Thm_P2M_DeGiorgi_c_crossover__le_one_0b4dcf2f3df3
-- name    : P2M_DeGiorgi_c_crossover__le_one_0b4dcf2f3df3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:07.459675+00:00
-- url     : https://prove2.me/theorems/e7f26457-7459-5df5-91b3-e97eb46a641d
-- title:
--   P2 M De Giorgi c crossover  le one 0b4dcf2f3df3: P2 M De Giorgi c crossover  le one 0b4dcf2f3df3
-- statement:
--   The P2 M De Giorgi c crossover  le one 0b4dcf2f3df3 construction uses the P2 M De Giorgi c crossover  le one 0b4dcf2f3df3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L713-L719
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L713-L719

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)

theorem P2M_DeGiorgi_c_crossover__le_one_0b4dcf2f3df3 : c_crossover' d ≤ 1 := by sorry

alias «DeGiorgi».«c_crossover'_le_one» := P2M_DeGiorgi_c_crossover__le_one_0b4dcf2f3df3
