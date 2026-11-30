-- Prove2me | Theorems.hex_f5.hex_1c.Thm_P2M_GlobalTheory_DetEqv_Transl_tens_mem__e47de453bd8a
-- name    : P2M_GlobalTheory_DetEqv_Transl_tens_mem__e47de453bd8a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:22:15.629257+00:00
-- url     : https://prove2.me/theorems/f51ca06d-8d08-4334-b35b-c014e5ea2129
-- title:
--   P2 M Global Theory Det Eqv Transl tens mem  e47de453bd8a: P2 M Global Theory Det Eqv Transl tens mem  e47de453bd8a
-- statement:
--   The P2 M Global Theory Det Eqv Transl tens mem  e47de453bd8a construction uses the P2 M Global Theory Det Eqv Transl tens mem  e47de453bd8a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfFiberIntegral.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfFiberIntegral.lean#L35-L41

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
omit [AddCommGroup A]

theorem P2M_GlobalTheory_DetEqv_Transl_tens_mem__e47de453bd8a {φ : A → ℂ} (hφ : φ ∈ SB A) {f : Z → ℂ} (hf : f ∈ SB Z) :
    (fun y : A × Z => f y.2 * φ y.1) ∈ SB (A × Z) := by sorry

alias «GlobalTheory».«DetEqv».«Transl».«tens_mem'» := P2M_GlobalTheory_DetEqv_Transl_tens_mem__e47de453bd8a
