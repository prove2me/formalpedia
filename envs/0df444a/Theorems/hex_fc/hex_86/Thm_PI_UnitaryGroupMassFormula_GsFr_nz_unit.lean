-- Prove2me | Theorems.hex_fc.hex_86.Thm_PI_UnitaryGroupMassFormula_GsFr_nz_unit
-- name    : PI.UnitaryGroupMassFormula.GsFr.nz_unit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:32:52.690052+00:00
-- url     : https://prove2.me/theorems/fc86205b-7027-479c-9ef5-347cfe38dc20
-- title:
--   Gs Fr: nz unit
-- statement:
--   The Gs Fr construction uses the nz unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HmSelfRe.lean#L177-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HmSelfRe.lean#L177-L188

import Definitions.hex_68.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_IsotropicSubspaceEqPrimed
import Definitions.hex_a9.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HmSelfRe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}

theorem PI.UnitaryGroupMassFormula.GsFr.nz_unit {p : Fin (2 * r + k + 1) → ℂ} (hp : 0 < (herm (Hpk k r) p p).re) :
    herm (Hpk k r) (nz k r p) (nz k r p) = 1 := by sorry
