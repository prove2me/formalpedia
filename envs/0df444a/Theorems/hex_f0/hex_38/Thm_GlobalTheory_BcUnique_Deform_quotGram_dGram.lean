-- Prove2me | Theorems.hex_f0.hex_38.Thm_GlobalTheory_BcUnique_Deform_quotGram_dGram
-- name    : GlobalTheory.BcUnique.Deform.quotGram_dGram
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:26:45.650934+00:00
-- url     : https://prove2.me/theorems/f038d55d-ef59-51f8-8e59-ca51a1e8a192
-- title:
--   Deform: quot Gram d Gram
-- statement:
--   The Deform construction uses the quot Gram d Gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDeformationToSplit.lean#L76-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDeformationToSplit.lean#L76-L80

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_a4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormLeOpNormBlockDiagonal
import Definitions.hex_34.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeformationToSplit
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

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
open Set Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open ReciprocityTheory.AnForm.M (crd0 crd1 projectiveLineChartAtZero projectiveLineChartAtInfinity)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open scoped ContDiff ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.BcUnique GlobalTheory.BcUnique.Deform
variable {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
omit [Fintype l] [DecidableEq l]

theorem GlobalTheory.BcUnique.Deform.quotGram_dGram (u v : ℂ) (H : Matrix (m ⊕ l) (m ⊕ l) ℂ) :
    quotGram (dGram u v H (quotGram H)) = (u * conj u + v * conj v) • quotGram H := by sorry
