-- Prove2me | Theorems.hex_f9.hex_68.Thm_GlobalTheory_adicCompletion_mem_integers_of_isIntegral_int
-- name    : GlobalTheory.adicCompletion_mem_integers_of_isIntegral_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:47:09.098445+00:00
-- url     : https://prove2.me/theorems/f968ea86-446d-4a12-84e0-726a738a7489
-- title:
--   Global Theory: adic Completion mem integers of is Integral int
-- statement:
--   The Global Theory construction uses the adic Completion mem integers of is Integral int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplittingFstMemIntegers.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplittingFstMemIntegers.lean#L9-L16

import Mathlib
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_91.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplittingFstMemIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.adicCompletion_mem_integers_of_isIntegral_int {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {y : v.adicCompletion F} (hy : IsIntegral ℤ y) :
    y ∈ v.adicCompletionIntegers F := by sorry
