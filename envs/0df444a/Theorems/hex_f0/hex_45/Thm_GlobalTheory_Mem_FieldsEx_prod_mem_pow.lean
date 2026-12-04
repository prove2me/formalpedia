-- Prove2me | Theorems.hex_f0.hex_45.Thm_GlobalTheory_Mem_FieldsEx_prod_mem_pow
-- name    : GlobalTheory.Mem.FieldsEx.prod_mem_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:57:52.719812+00:00
-- url     : https://prove2.me/theorems/f0456d31-d458-544f-ab07-69b0edfab161
-- title:
--   Fields Ex: prod mem pow
-- statement:
--   The Fields Ex construction uses the prod mem pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypeNormOfKummer.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypeNormOfKummer.lean#L39-L41

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_ad.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeckeIdealEqOfRay
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.FieldsEx
variable {E : Type} [Field E] [NumberField E] {h : ℕ}

theorem GlobalTheory.Mem.FieldsEx.prod_mem_pow {ι : Type} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ powIdealElts E h) :
    ∏ i ∈ s, f i ∈ powIdealElts E h := by sorry
