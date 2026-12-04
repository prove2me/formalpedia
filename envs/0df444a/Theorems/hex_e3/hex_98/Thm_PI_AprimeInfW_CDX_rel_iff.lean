-- Prove2me | Theorems.hex_e3.hex_98.Thm_PI_AprimeInfW_CDX_rel_iff
-- name    : PI.AprimeInfW.CDX.rel_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:59:55.147933+00:00
-- url     : https://prove2.me/theorems/e3988d3c-5e90-5cf2-b85a-026710619d7c
-- title:
--   CDX: rel iff
-- statement:
--   The CDX construction uses the rel iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/CayDensEx.lean#L189-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/CayDensEx.lean#L189-L198

import Mathlib
import Definitions.hex_8b.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SumLPresHolds
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_8c.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensExHaar
import Definitions.hex_99.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensEx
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
open MeasureTheory Topology Metric Matrix Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped ENNReal
open PI.AprimeInfW.CDX
variable {n : ℕ} (ε : Fin n → Bool)

theorem PI.AprimeInfW.CDX.rel_iff (g : Formalism.REAL.UJ ε) (x : gLie ε) :
    HcS.BasicNotions.UpqT.mat (phiC ε g) * ((1 + 1) - (psiC ε x).1) =
        (1 + 1) + (psiC ε x).1 ↔
      (((g : (Matrix (Fin n) (Fin n) ℂ)ˣ)) : Matrix (Fin n) (Fin n) ℂ) *
          (2 - unrealify (x : EuclideanSpace ℝ (Fin n × Fin n × Bool))) =
        2 + unrealify (x : EuclideanSpace ℝ (Fin n × Fin n × Bool)) := by sorry
