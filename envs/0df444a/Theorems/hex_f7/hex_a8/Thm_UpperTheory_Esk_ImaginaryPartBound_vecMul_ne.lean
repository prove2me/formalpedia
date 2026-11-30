-- Prove2me | Theorems.hex_f7.hex_a8.Thm_UpperTheory_Esk_ImaginaryPartBound_vecMul_ne
-- name    : UpperTheory.Esk.ImaginaryPartBound.vecMul_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:14:58.743381+00:00
-- url     : https://prove2.me/theorems/f7a82f2e-5c36-4d5b-8580-4f0ccae114b2
-- title:
--   Imaginary Part Bound: vec Mul ne
-- statement:
--   The Imaginary Part Bound construction uses the vec Mul ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L230-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L230-L234

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.ImaginaryPartBound.vecMul_ne (δ : GL (Fin 2) F) : (![0, 1] : Fin 2 → F) ᵥ* δ.val ≠ 0 := by sorry
