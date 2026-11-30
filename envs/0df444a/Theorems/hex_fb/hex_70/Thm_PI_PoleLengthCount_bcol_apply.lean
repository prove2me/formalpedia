-- Prove2me | Theorems.hex_fb.hex_70.Thm_PI_PoleLengthCount_bcol_apply
-- name    : PI.PoleLengthCount.bcol_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:21:32.508691+00:00
-- url     : https://prove2.me/theorems/fb707cdb-b7ab-5c88-9576-18e79d398581
-- title:
--   Pole Length Count: bcol apply
-- statement:
--   The Pole Length Count construction uses the bcol apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/YmDeriv.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/YmDeriv.lean#L77-L78

import Definitions.hex_0f.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_YmDerivSt
import Definitions.hex_8b.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorRep
import Definitions.hex_09.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_YmDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}

theorem PI.PoleLengthCount.bcol_apply {N : ℕ} (jj : Fin N) (α : Fin (WeightFamilies.dimY D j) → ℕ) (p : Idx D j N) :
    PoleLengthBounds.bcol jj α p = if p.2 = jj then Fin.cases (motive := fun _ => ℕ) 0 α p.1 else 0 := by sorry
