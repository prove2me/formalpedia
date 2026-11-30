-- Prove2me | Theorems.hex_fd.hex_ab.Thm_UpperTheory_TNZ_P_indExt_one_mem_KC
-- name    : UpperTheory.TNZ.P_indExt.one_mem_KC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:38:37.949738+00:00
-- url     : https://prove2.me/theorems/fdabee48-b628-5a5e-91ac-cd639fbad7ce
-- title:
--   P ind Ext: one mem KC
-- statement:
--   The P ind Ext construction uses the one mem KC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PIndExt.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PIndExt.lean#L45-L49

import Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_cb.hex_77.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PIndExt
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
open scoped TensorProduct Pointwise
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.P_indExt
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.TNZ.P_indExt.one_mem_KC (n r : ℕ) : (1 : GL (Fin n) k) ∈ KC k n r := by sorry
