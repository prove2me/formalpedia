-- Prove2me | Theorems.hex_f3.hex_db.Thm_PositivityTheory_KReal_dualAct_lie
-- name    : PositivityTheory.KReal.dualAct_lie
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T12:57:20.748278+00:00
-- url     : https://prove2.me/theorems/f3db38c0-a202-5653-95d6-861b29059b30
-- title:
--   KReal: dual Act lie
-- statement:
--   The KReal construction uses the dual Act lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/CoreNonv.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/CoreNonv.lean#L76-L82

import Definitions.hex_55.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreGraph
import Definitions.hex_99.hex_52.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDelta
import Definitions.hex_5d.hex_26.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreProj
import Definitions.hex_55.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreNonv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
variable {p q : ℕ}

theorem PositivityTheory.KReal.dualAct_lie {B : Type} [AddCommGroup B] [Module ℂ B] {ρ : Mat p q →ₗ[ℂ] Module.End ℂ B}
    (h : IsLie ρ) (c : ℂ) : IsLie (dualAct ρ c) := by sorry
