-- Prove2me | Theorems.hex_fa.hex_6c.Thm_PI_PoleLengthCount_colDeriv_of
-- name    : PI.PoleLengthCount.colDeriv_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:48:21.010646+00:00
-- url     : https://prove2.me/theorems/fa6c5010-3c50-5af3-b0e1-f9f964e6934d
-- title:
--   Pole Length Count: col Deriv of
-- statement:
--   The Pole Length Count construction uses the col Deriv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/ColDeriv.lean#L28-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/ColDeriv.lean#L28-L54

import Definitions.hex_bc.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Vanish
import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_e7.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_ColDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}

theorem PI.PoleLengthCount.colDeriv_of (hTH : PoleLengthBounds.TaylorHasse) (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) :
    ColDeriv G la := by sorry
