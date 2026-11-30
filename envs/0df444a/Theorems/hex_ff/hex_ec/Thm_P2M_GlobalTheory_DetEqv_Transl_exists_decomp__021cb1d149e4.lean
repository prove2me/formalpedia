-- Prove2me | Theorems.hex_ff.hex_ec.Thm_P2M_GlobalTheory_DetEqv_Transl_exists_decomp__021cb1d149e4
-- name    : P2M_GlobalTheory_DetEqv_Transl_exists_decomp__021cb1d149e4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:22:16.09345+00:00
-- url     : https://prove2.me/theorems/ffec7c25-4866-4808-82db-ed7f187f9878
-- title:
--   P2 M Global Theory Det Eqv Transl exists decomp  021cb1d149e4: P2 M Global Theory Det Eqv Transl exists decomp  021cb1d149e4
-- statement:
--   The P2 M Global Theory Det Eqv Transl exists decomp  021cb1d149e4 construction uses the P2 M Global Theory Det Eqv Transl exists decomp  021cb1d149e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfFiberIntegral.lean#L72-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfFiberIntegral.lean#L72-L98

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

theorem P2M_GlobalTheory_DetEqv_Transl_exists_decomp__021cb1d149e4 {U : AddSubgroup A} (hU : IsOpen (U : Set A)) {G : A × Z → ℂ} (hG : G ∈ SB (A × Z))
    (hinv : ∀ u ∈ U, ∀ y : A × Z, G (y.1 + u, y.2) = G y) :
    ∃ T : Finset (A ⧸ U), ∀ y : A × Z,
      G y = ∑ q ∈ T, G (q.out, y.2) * (U : Set A).indicator (fun _ => (1 : ℂ)) (y.1 - q.out) := by sorry

alias «GlobalTheory».«DetEqv».«Transl».«exists_decomp'» := P2M_GlobalTheory_DetEqv_Transl_exists_decomp__021cb1d149e4
