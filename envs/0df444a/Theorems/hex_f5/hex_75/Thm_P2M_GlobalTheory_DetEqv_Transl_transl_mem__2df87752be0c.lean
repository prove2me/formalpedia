-- Prove2me | Theorems.hex_f5.hex_75.Thm_P2M_GlobalTheory_DetEqv_Transl_transl_mem__2df87752be0c
-- name    : P2M_GlobalTheory_DetEqv_Transl_transl_mem__2df87752be0c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:22:09.407133+00:00
-- url     : https://prove2.me/theorems/f575212f-a2a3-5235-b8c0-841a31a22bbf
-- title:
--   P2 M Global Theory Det Eqv Transl transl mem  2df87752be0c: P2 M Global Theory Det Eqv Transl transl mem  2df87752be0c
-- statement:
--   The P2 M Global Theory Det Eqv Transl transl mem  2df87752be0c construction uses the P2 M Global Theory Det Eqv Transl transl mem  2df87752be0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfFiberIntegral.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfFiberIntegral.lean#L45-L48

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_48.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TranslationInvariantSchwartzBruhatMapFactorsInte
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SplitWeil.HaarFactor
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.Transl
variable {A Z : Type*} [TopologicalSpace Z] [AddCommGroup A] [TopologicalSpace A]
variable [IsTopologicalAddGroup A]

theorem P2M_GlobalTheory_DetEqv_Transl_transl_mem__2df87752be0c {G : A × Z → ℂ} (hG : G ∈ SB (A × Z)) (c : A) :
    (fun y : A × Z => G (y.1 - c, y.2)) ∈ SB (A × Z) := by sorry

alias «GlobalTheory».«DetEqv».«Transl».«transl_mem'» := P2M_GlobalTheory_DetEqv_Transl_transl_mem__2df87752be0c
