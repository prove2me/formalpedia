-- Prove2me | Theorems.hex_fd.hex_4d.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_gz_eI
-- name    : PI.UnitaryGroupMassFormula.DLm.NBk.gz_eI
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:56:17.495729+00:00
-- url     : https://prove2.me/theorems/fd4dfaf0-28c0-573a-80e1-c63aa99784a3
-- title:
--   NBk: gz e I
-- statement:
--   The NBk construction uses the gz e I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L353-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L353-L357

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
omit Bm S

theorem PI.UnitaryGroupMassFormula.DLm.NBk.gz_eI {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (g : B.Mat k r) (a : Fin r) :
    (g *ᵥ z) (eI k r a) = ∑ j, g (eI k r a) (wI k r j) * z (wI k r j) := by sorry
