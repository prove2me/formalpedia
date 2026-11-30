-- Prove2me | Theorems.hex_f2.hex_e0.Thm_PI_TermsAtPtFiniteW_FrameW_aaS_eq
-- name    : PI.TermsAtPtFiniteW.FrameW.aaS_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:02:10.938102+00:00
-- url     : https://prove2.me/theorems/f2e0cdb1-9033-57b9-9d5e-6aa37a8f7521
-- title:
--   Frame W: aa S eq
-- statement:
--   The Frame W construction uses the aa S eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/FrameOp.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/FrameOp.lean#L63-L68

import Mathlib
import Definitions.hex_11.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FrameL
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_94.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FrameOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.FrameW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.TermsAtPtFiniteW.HeisW
  PI.TermsAtPtFiniteW.LeviW
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.TermsAtPtFiniteW.FrameW.aaS_eq (D : D7) (a : Fin D.R.rS) :
    Formalism.L2.SG.Saturated.aaS D a = (ddS D ^ (D.R.rS - a.1))⁻¹ := by sorry
