-- Prove2me | Theorems.hex_fa.hex_f2.Thm_P2M_PositivityTheory_Rg_BcB_CG_HeightGrowth_posLog_nonneg__d40fe44870e4
-- name    : P2M_PositivityTheory_Rg_BcB_CG_HeightGrowth_posLog_nonneg__d40fe44870e4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:50:25.103758+00:00
-- url     : https://prove2.me/theorems/faf22bb9-e60d-57dc-9fb8-e66c5b680376
-- title:
--   P2 M Positivity Theory Rg Bc B CG Height Growth pos Log nonneg  d40fe44870e4: P2 M Positivity Theory Rg Bc B CG Height Growth pos Log nonneg  d40fe44870e4
-- statement:
--   The P2 M Positivity Theory Rg Bc B CG Height Growth pos Log nonneg  d40fe44870e4 construction uses the P2 M Positivity Theory Rg Bc B CG Height Growth pos Log nonneg  d40fe44870e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PGrowth.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PGrowth.lean#L26-L27

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_79.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_LeftInv
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_dd.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.HeightGrowth
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_PositivityTheory_Rg_BcB_CG_HeightGrowth_posLog_nonneg__d40fe44870e4 (x : ℝ) : 0 ≤ Real.posLog x := by sorry

alias «PositivityTheory».«Rg».«BcB».«CG».«HeightGrowth».«posLog_nonneg'» := P2M_PositivityTheory_Rg_BcB_CG_HeightGrowth_posLog_nonneg__d40fe44870e4
