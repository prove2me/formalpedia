-- Prove2me | Theorems.hex_f4.hex_1a.Thm_GlobalTheory_UPel_HT_SplitC_evalTensor_tmul
-- name    : GlobalTheory.UPel.HT.SplitC.evalTensor_tmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:54:53.118864+00:00
-- url     : https://prove2.me/theorems/f41ae21f-801d-5382-ac80-75f77367e4df
-- title:
--   Split C: eval Tensor tmul
-- statement:
--   The Split C construction uses the eval Tensor tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingHomOrderPiMatrixEmbeddings.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingHomOrderPiMatrixEmbeddings.lean#L47-L49

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_8b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomOrderPiMatrixEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.SplitC
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix TensorProduct
open GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.UPel.HT.SplitC.evalTensor_tmul (F : Type) [Field F] (κ : ℤ_[p] →+* ℂ) (τ : F →+* ℂ) (c : 𝓞 F) (z : ℤ_[p]) :
    evalTensor F κ τ (c ⊗ₜ z) = τ (c : F) * κ z := by sorry
