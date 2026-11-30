-- Prove2me | Theorems.hex_f1.hex_8a.Thm_GlobalTheory_HeckeUnrTrivial_eq_one_of_val_eq_one
-- name    : GlobalTheory.HeckeUnrTrivial.eq_one_of_val_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T10:30:37.895546+00:00
-- url     : https://prove2.me/theorems/f18a4df9-178f-5f19-af85-fdb7b24b0135
-- title:
--   Hecke Unr Trivial: eq one of val eq one
-- statement:
--   The Hecke Unr Trivial construction uses the eq one of val eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqOneOfInfOfVal.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqOneOfInfOfVal.lean#L11-L16

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_11.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfInfOfVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain NumberField.mixedEmbedding Classical
open scoped ContDiff
open Formalism.L2.Host (HChar)
open GlobalTheory GlobalTheory.HeckeUnrTrivial

theorem GlobalTheory.HeckeUnrTrivial.eq_one_of_val_eq_one {K : Type} [Field K] [NumberField K] (χ : HChar K)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), χ.UnrAt v → χ.val v = 1) : χ = 1 := by sorry
