-- Prove2me | Theorems.hex_e3.hex_06.Thm_Formalism_MainNotions_ColumnSystems_Pf_symVar_mem
-- name    : Formalism.MainNotions.ColumnSystems.Pf.symVar_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:13:43.994944+00:00
-- url     : https://prove2.me/theorems/e306b6b9-16ad-5a72-a35f-ede4aa1f6622
-- title:
--   Pf: sym Var mem
-- statement:
--   The Pf construction uses the sym Var mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockSupported.lean#L293-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockSupported.lean#L293-L303

import Definitions.hex_ef.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FtFockZeroLeft
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_19.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockSupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.symVar_mem (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT))
    (v : BVar (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t) : symVar C0 CE1 CE2 X j v ∈ segVars X j := by sorry
