-- Prove2me | Theorems.hex_ec.hex_72.Thm_PI_IwaMeasEx_Gauge_ZetaZeros_trotter_entry
-- name    : PI.IwaMeasEx.Gauge.ZetaZeros.trotter_entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:26:12.859373+00:00
-- url     : https://prove2.me/theorems/ec722dac-2b06-5241-80c0-833079a82cb3
-- title:
--   Zeta Zeros: trotter entry
-- statement:
--   The Zeta Zeros construction uses the trotter entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/NormExpSubOneSubLe.lean#L196-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/NormExpSubOneSubLe.lean#L196-L206

import Definitions.hex_7e.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RiemHaarOfSteps
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Gauge PI.IwaMeasEx.Gauge.ZetaZeros
open Filter Topology Formalism.MainNotions.S
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem PI.IwaMeasEx.Gauge.ZetaZeros.trotter_entry {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    Tendsto (fun k : ℕ => ((NormedSpace.exp ((k : ℝ)⁻¹ • A) * NormedSpace.exp ((k : ℝ)⁻¹ • B)) ^ k) i j)
      atTop (𝓝 (NormedSpace.exp (A + B) i j)) := by sorry
