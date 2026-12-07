-- Prove2me | Theorems.hex_e4.hex_09.Thm_GlobalTheory_ThetaSiegelRat_mul_diagCols_transpose
-- name    : GlobalTheory.ThetaSiegelRat.mul_diagCols_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:14:19.955433+00:00
-- url     : https://prove2.me/theorems/e4098321-c09a-50c7-847c-a0daabc7aa62
-- title:
--   Theta Siegel Rat: mul diag Cols transpose
-- statement:
--   The Theta Siegel Rat construction uses the mul diag Cols transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSumDoubledWeilFixedDiagonalStabilizer.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSumDoubledWeilFixedDiagonalStabilizer.lean#L54-L56

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_d4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumDiagonalIntegralRationalHeisenbergStatement
import Definitions.hex_e1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicModuleNormRationalUnitEqOneStatement
import Definitions.hex_70.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumDoubledWeilFixedDiagonalStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaSiegelRat

theorem GlobalTheory.ThetaSiegelRat.mul_diagCols_transpose {R : Type} [CommRing R] {a b : ℕ} (z : Matrix (Fin a) (Fin b) R) :
    z * (diagCols (Fin b) : Matrix (Fin b ⊕ Fin b) (Fin b) R)ᵀ = Matrix.fromCols z z := by sorry
