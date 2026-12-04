-- Prove2me | Theorems.hex_f0.hex_9c.Thm_GlobalTheory_AmbNormTie_hform_eq_sum
-- name    : GlobalTheory.AmbNormTie.hform_eq_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:27:30.044913+00:00
-- url     : https://prove2.me/theorems/f09c4af4-4ab4-5279-8e65-1f5a6478f5a3
-- title:
--   Amb Norm Tie: hform eq sum
-- statement:
--   The Amb Norm Tie construction uses the hform eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormAtStandardFrameEqNormComplexForm.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormAtStandardFrameEqNormComplexForm.lean#L13-L17

import Mathlib
import Definitions.hex_4a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrmOfPosDef
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
import Definitions.hex_6f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefMapEmbeddingOfPositiveAtPlaceStatement
import Definitions.hex_1b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TargetMtOfAmbTie
import Definitions.hex_51.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormAtStandardFrameEqNormComplexForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.DIV Formalism.L2.Rows GlobalTheory.AmbCrd
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.AmbNormTie
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem GlobalTheory.AmbNormTie.hform_eq_sum {n : ℕ} (H : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    Formalism.DivisionValues.hform H x y = ∑ i, ∑ j, star (x i) * H i j * y j := by sorry
