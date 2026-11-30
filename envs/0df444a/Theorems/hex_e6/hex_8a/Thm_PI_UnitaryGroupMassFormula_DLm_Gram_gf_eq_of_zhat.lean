-- Prove2me | Theorems.hex_e6.hex_8a.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_gf_eq_of_zhat
-- name    : PI.UnitaryGroupMassFormula.DLm.Gram.gf_eq_of_zhat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:56:05.320685+00:00
-- url     : https://prove2.me/theorems/e68a5a4a-ea17-5c8d-8feb-1b50c15a2a63
-- title:
--   Gram: gf eq of zhat
-- statement:
--   The Gram construction uses the gf eq of zhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/GfEqOfZhat.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/GfEqOfZhat.lean#L88-L91

import Definitions.hex_b7.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFdGramCut
import Definitions.hex_29.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_UnipotentHaarConjInvariant
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_9b.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GfEqOfZhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm PI.UnitaryGroupMassFormula.DLm.Gram

theorem PI.UnitaryGroupMassFormula.DLm.Gram.gf_eq_of_zhat {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {g₁ g₂ : B.Mat k r}
    (h : Zhat k r z z' g₁ = Zhat k r z z' g₂) : Gf k r z z' g₂ = Gf k r z z' g₁ := by sorry
