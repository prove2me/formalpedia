-- Prove2me | Theorems.hex_e0.hex_20.Thm_P2M_GlobalTheory_T_integral_sub_of_isForm__2c413ac9e8c5
-- name    : P2M_GlobalTheory_T_integral_sub_of_isForm__2c413ac9e8c5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:24:40.449129+00:00
-- url     : https://prove2.me/theorems/e02082a4-155b-50d6-9dfd-02fe28d24220
-- title:
--   P2 M Global Theory T integral sub of is Form  2c413ac9e8c5: P2 M Global Theory T integral sub of is Form  2c413ac9e8c5
-- statement:
--   The P2 M Global Theory T integral sub of is Form  2c413ac9e8c5 construction uses the P2 M Global Theory T integral sub of is Form  2c413ac9e8c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSubOfIsFormStatement.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSubOfIsFormStatement.lean#L9-L12

import Mathlib
import Definitions.hex_8e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsForm
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_e4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_integral_sub_of_isForm__2c413ac9e8c5 : ∀ {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (α β : A.Fld), A.IsForm α → A.IsForm β →
    A.integral (α - β) = A.integral α - A.integral β := by sorry

alias «GlobalTheory».«T».«integral_sub_of_isForm'» := P2M_GlobalTheory_T_integral_sub_of_isForm__2c413ac9e8c5
