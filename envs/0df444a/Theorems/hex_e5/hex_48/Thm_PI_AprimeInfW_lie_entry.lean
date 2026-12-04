-- Prove2me | Theorems.hex_e5.hex_48.Thm_PI_AprimeInfW_lie_entry
-- name    : PI.AprimeInfW.lie_entry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:34:35.553643+00:00
-- url     : https://prove2.me/theorems/e548ea7e-c222-5f7f-9a70-8cde2b50cd06
-- title:
--   Aprime Inf W: lie entry
-- statement:
--   The Aprime Inf W construction uses the lie entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PlaceV.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PlaceV.lean#L95-L98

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

theorem PI.AprimeInfW.lie_entry (ε : Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (Xᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * X) i j =
      star (X j i) * (if ε j then 1 else -1) + (if ε i then 1 else -1) * X i j := by sorry
