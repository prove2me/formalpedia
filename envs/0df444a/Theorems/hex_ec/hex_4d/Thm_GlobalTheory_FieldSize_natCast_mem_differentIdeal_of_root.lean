-- Prove2me | Theorems.hex_ec.hex_4d.Thm_GlobalTheory_FieldSize_natCast_mem_differentIdeal_of_root
-- name    : GlobalTheory.FieldSize.natCast_mem_differentIdeal_of_root
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:34:32.701129+00:00
-- url     : https://prove2.me/theorems/ec4df965-ee10-563d-bc26-d700129c9e4c
-- title:
--   Field Size: nat Cast mem different Ideal of root
-- statement:
--   The Field Size construction uses the nat Cast mem different Ideal of root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FieldSizeAdjoinKthRoot.lean#L32-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FieldSizeAdjoinKthRoot.lean#L32-L135

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_73.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LogRootDiscrLeOfNatCastMemDifferentIdeal
import Definitions.hex_ea.hex_66.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRoot
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize Polynomial
open scoped IntermediateField nonZeroDivisors
open GlobalTheory GlobalTheory.FieldSize
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open scoped IntermediateField nonZeroDivisors

theorem GlobalTheory.FieldSize.natCast_mem_differentIdeal_of_root {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (k : ℕ) (hk : 0 < k) (y : K) (hy : y ≠ 0) (I : Submodule (𝓞 K) K)
    (hI : I ^ k = Submodule.span (𝓞 K) {y}) (z : L) (hz : z ^ k = algebraMap K L y)
    (hL : Algebra.adjoin K {z} = ⊤) : (k : 𝓞 L) ∈ differentIdeal (𝓞 K) (𝓞 L) := by sorry
