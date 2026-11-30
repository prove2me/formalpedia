-- Prove2me | Theorems.hex_e9.hex_b1.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_cm_skew
-- name    : PI.UnitaryGroupMassFormula.DLm.NBk.cm_skew
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:56:15.778357+00:00
-- url     : https://prove2.me/theorems/e9b1f37f-ea5b-5f0b-a34c-c0799e451dc8
-- title:
--   NBk: cm skew
-- statement:
--   The NBk construction uses the cm skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L210-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L210-L219

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
open PI.UnitaryGroupMassFormula.DLm.NBk
variable {k r : ℕ}
variable (Bm : Matrix (Fin r) (Fin (k + 1)) ℂ) (S : Matrix (Fin r) (Fin r) ℂ)

theorem PI.UnitaryGroupMassFormula.DLm.NBk.cm_skew (hS : Sᴴ = -S) (a b : Fin r) :
    cmOf k r Bm S a b + star (cmOf k r Bm S b a) + (Bm * Matrix.diagonal (hW k) * Bmᴴ) a b = 0 := by sorry
