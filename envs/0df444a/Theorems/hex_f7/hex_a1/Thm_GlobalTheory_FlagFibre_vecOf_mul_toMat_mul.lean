-- Prove2me | Theorems.hex_f7.hex_a1.Thm_GlobalTheory_FlagFibre_vecOf_mul_toMat_mul
-- name    : GlobalTheory.FlagFibre.vecOf_mul_toMat_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T01:14:25.486484+00:00
-- url     : https://prove2.me/theorems/f7a1bd2e-f717-5806-a9f0-c742ffff365f
-- title:
--   Flag Fibre: vec Of mul to Mat mul
-- statement:
--   The Flag Fibre construction uses the vec Of mul to Mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VecOfMulToMatMul.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VecOfMulToMatMul.lean#L10-L16

import Mathlib
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockOrderedSumEquivTrueIndex
import Definitions.hex_ab.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VecOfMulToMatMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.FlagFibre
open scoped ComplexOrder ENNReal
open scoped Kronecker
open GlobalTheory GlobalTheory.FlagFibre

theorem GlobalTheory.FlagFibre.vecOf_mul_toMat_mul {p q : ℕ} (R : Matrix (Fin p) (Fin p) ℂ) (T : Matrix (Fin q) (Fin q) ℂ)
    (v : Fin p × Fin q → ℂ) : Formalism.MJ.vecOf (R * toMat v * T) = Matrix.toLin' (R ⊗ₖ Tᵀ) v := by sorry
