-- Prove2me | Theorems.hex_ed.hex_cb.Thm_GlobalTheory_CompactHowe_PolyTensor_prodRename_apply
-- name    : GlobalTheory.CompactHowe.PolyTensor.prodRename_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:53:38.276883+00:00
-- url     : https://prove2.me/theorems/edcb3798-dbf2-4f76-b0b2-1668eb88c644
-- title:
--   Poly Tensor: prod Rename apply
-- statement:
--   The Poly Tensor construction uses the prod Rename apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEquivariantPiTensorPolynomialBilinear.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEquivariantPiTensorPolynomialBilinear.lean#L22-L24

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_03.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivariantPiTensorPolynomialBilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompactHowe GlobalTheory.CompactHowe.PolyTensor
open MvPolynomial
variable {ι σ : Type} [Fintype ι]

theorem GlobalTheory.CompactHowe.PolyTensor.prodRename_apply [DecidableEq ι] (P : ι → MvPolynomial σ ℂ) :
    prodRename P = ∏ i, rename (Prod.mk i) (P i) := by sorry
