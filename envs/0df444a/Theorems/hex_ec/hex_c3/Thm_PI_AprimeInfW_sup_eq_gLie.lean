-- Prove2me | Theorems.hex_ec.hex_c3.Thm_PI_AprimeInfW_sup_eq_gLie
-- name    : PI.AprimeInfW.sup_eq_gLie
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:59:04.483431+00:00
-- url     : https://prove2.me/theorems/ecc38ea1-d5ff-5686-bbaf-c968cba65d5a
-- title:
--   Aprime Inf W: sup eq g Lie
-- statement:
--   The Aprime Inf W construction uses the sup eq g Lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PlaceV.lean#L119-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PlaceV.lean#L119-L143

import Mathlib
import Definitions.hex_75.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceCh
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_5e.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped Matrix
variable {n : ℕ}

theorem PI.AprimeInfW.sup_eq_gLie (ε : Fin n → Bool) (S : Finset (Fin n)) :
    (subC ε S).map (rlM n) ⊔ (subB ε S).map (rlM n) = gLie ε := by sorry
