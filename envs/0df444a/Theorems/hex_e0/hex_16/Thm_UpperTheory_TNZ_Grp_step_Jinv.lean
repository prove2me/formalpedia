-- Prove2me | Theorems.hex_e0.hex_16.Thm_UpperTheory_TNZ_Grp_step_Jinv
-- name    : UpperTheory.TNZ.Grp.step_Jinv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:24:54.27241+00:00
-- url     : https://prove2.me/theorems/e0166e58-75cc-58b8-8bf5-b944a29f7bfa
-- title:
--   Grp: step Jinv
-- statement:
--   The Grp construction uses the step Jinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PJinv.lean#L104-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PJinv.lean#L104-L128

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_5e.hex_3d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PJinv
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
open P_Jinv

theorem UpperTheory.TNZ.Grp.step_Jinv : JacquetInverseProp G := by sorry
