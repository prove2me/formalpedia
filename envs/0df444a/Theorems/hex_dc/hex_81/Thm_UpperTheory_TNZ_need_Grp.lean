-- Prove2me | Theorems.hex_dc.hex_81.Thm_UpperTheory_TNZ_need_Grp
-- name    : UpperTheory.TNZ.need_Grp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:12:23.563489+00:00
-- url     : https://prove2.me/theorems/dc819000-4e97-5c46-9377-4573fc107742
-- title:
--   TNZ: need Grp
-- statement:
--   The TNZ construction uses the need Grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/NeedCProps.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/NeedCProps.lean#L69-L73

import Definitions.hex_f3.hex_32.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_JacNeZero
import Definitions.hex_ec.hex_7b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CJDefs
import Definitions.hex_45.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_FiniteDimensionalTranslationCoordinates
import Definitions.hex_a7.hex_ff.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NeedCProps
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
open UpperTheory UpperTheory.TNZ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.NonzeroTypeTheory

theorem UpperTheory.TNZ.need_Grp (hC : CSteps) : Need_Grp := by sorry
