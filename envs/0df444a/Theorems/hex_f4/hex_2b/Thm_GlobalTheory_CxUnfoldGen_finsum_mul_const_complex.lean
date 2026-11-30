-- Prove2me | Theorems.hex_f4.hex_2b.Thm_GlobalTheory_CxUnfoldGen_finsum_mul_const_complex
-- name    : GlobalTheory.CxUnfoldGen.finsum_mul_const_complex
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:28:43.398283+00:00
-- url     : https://prove2.me/theorems/f42b6ebc-b841-5be9-bf2d-7c91bb126a01
-- title:
--   Cx Unfold Gen: finsum mul const complex
-- statement:
--   The Cx Unfold Gen construction uses the finsum mul const complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugacyClassPartEqWeightMulKottwitzPointSum.lean#L219-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugacyClassPartEqWeightMulKottwitzPointSum.lean#L219-L220

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToVInjective
import Definitions.hex_98.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetEqFinsumOrbit
import Definitions.hex_99.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixLineConjIff
import Definitions.hex_f7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianPositivityInvariant
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugacyClassPartEqWeightMulKottwitzPointSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CxUnfoldGen
open GlobalTheory.CxUnfold

theorem GlobalTheory.CxUnfoldGen.finsum_mul_const_complex {α : Type} (g : α → ℂ) (w : ℂ) : ∑ᶠ i, g i * w = (∑ᶠ i, g i) * w := by sorry
