-- Prove2me | Theorems.hex_e6.hex_c8.Thm_P2M_GlobalTheory_MaxPoint_frameNorm_nonneg__46538695e925
-- name    : P2M_GlobalTheory_MaxPoint_frameNorm_nonneg__46538695e925
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:53:14.796614+00:00
-- url     : https://prove2.me/theorems/e6c84bb5-31c6-56f8-a586-fdc20fd3124d
-- title:
--   P2 M Global Theory Max Point frame Norm nonneg  46538695e925: P2 M Global Theory Max Point frame Norm nonneg  46538695e925
-- statement:
--   The P2 M Global Theory Max Point frame Norm nonneg  46538695e925 construction uses the P2 M Global Theory Max Point frame Norm nonneg  46538695e925 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfFrameNormEqZero.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfFrameNormEqZero.lean#L21-L22

import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_0b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfFrameNormEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice
open Polynomial (nthRootsFinset)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open MeasureTheory
open GlobalTheory GlobalTheory.MaxPoint

theorem P2M_GlobalTheory_MaxPoint_frameNorm_nonneg__46538695e925 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) : 0 ≤ frameNorm A x := by sorry

alias «GlobalTheory».«MaxPoint».«frameNorm_nonneg'» := P2M_GlobalTheory_MaxPoint_frameNorm_nonneg__46538695e925
