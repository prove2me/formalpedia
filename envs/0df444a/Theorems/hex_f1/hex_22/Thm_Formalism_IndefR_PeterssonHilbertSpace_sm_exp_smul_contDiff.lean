-- Prove2me | Theorems.hex_f1.hex_22.Thm_Formalism_IndefR_PeterssonHilbertSpace_sm_exp_smul_contDiff
-- name    : Formalism.IndefR.PeterssonHilbertSpace.sm_exp_smul_contDiff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:53:58.342445+00:00
-- url     : https://prove2.me/theorems/f122ddc9-36bd-514d-8e4d-95aa4aa87c84
-- title:
--   Petersson Hilbert Space: sm exp smul cont Diff
-- statement:
--   The Petersson Hilbert Space construction uses the sm exp smul cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SmExpSmulContDiff.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SmExpSmulContDiff.lean#L20-L23

import Definitions.hex_38.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_PeterssonHilbertSpace
import Definitions.hex_c8.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_KFiniteSmoothVectors_Garding
import Definitions.hex_bc.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_KFiniteSmoothVectors_DenseWeakVectors
import Definitions.hex_43.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BesselDerivatives_ExpSup
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter
open scoped ContDiff InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.PeterssonHilbertSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem Formalism.IndefR.PeterssonHilbertSpace.sm_exp_smul_contDiff (X : Matrix (Fin n) (Fin n) ℂ) :
    ContDiff ℝ ∞ (fun s : ℝ => NormedSpace.exp (s • X)) := by sorry
