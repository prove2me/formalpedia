-- Prove2me | Theorems.hex_f8.hex_bf.Thm_GlobalTheory_MemN_TypesInhab_exists_char
-- name    : GlobalTheory.MemN.TypesInhab.exists_char
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:05:57.96797+00:00
-- url     : https://prove2.me/theorems/f8bf89d1-4ca0-5b12-8639-958a0e0da0b2
-- title:
--   Types Inhab: exists char
-- statement:
--   The Types Inhab construction uses the exists char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypesIdempotentCoefficients.lean#L75-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypesIdempotentCoefficients.lean#L75-L92

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_c1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharpoly
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.TypesInhab

theorem GlobalTheory.MemN.TypesInhab.exists_char {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A] (z : Subalgebra.center ℂ A) {t : A}
    (ht : t ≠ 0) (h : (z : A) * t = 0) : ∃ ω : Subalgebra.center ℂ A →ₐ[ℂ] ℂ, ω z = 0 := by sorry
