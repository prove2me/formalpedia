-- Prove2me | Theorems.hex_e3.hex_74.Thm_UpperTheory_TNZ_Grp_step_KC
-- name    : UpperTheory.TNZ.Grp.step_KC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:01:03.425026+00:00
-- url     : https://prove2.me/theorems/e37477cd-5f5a-5c98-8cba-0d1ce6ee55e0
-- title:
--   Grp: step KC
-- statement:
--   The Grp construction uses the step KC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/InPowAlgebraMap.lean#L116-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/InPowAlgebraMap.lean#L116-L133

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7f.hex_18.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_InPowAlgebraMap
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
open P_KC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.TNZ.Grp.step_KC {n : ℕ} (G : Grp k n) : CompactOpenKernelProp G := by sorry
