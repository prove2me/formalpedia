-- Prove2me | Theorems.hex_ec.hex_34.Thm_GroundTheory_Global_infiniteLocalSymbol_eq_one_iff
-- name    : GroundTheory.Global.infiniteLocalSymbol_eq_one_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:48:18.578534+00:00
-- url     : https://prove2.me/theorems/ec340225-ae9a-587a-a700-026d51af321d
-- title:
--   Global: infinite Local Symbol eq one iff
-- statement:
--   The Global construction uses the infinite Local Symbol eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/TrivialModulus.lean#L38-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/TrivialModulus.lean#L38-L66

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_de.hex_a0.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_Unramified
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped nonZeroDivisors
noncomputable section
universe u
variable (K : Type*) [Field K] [NumberField K] (L : Type*) [Field L] [Algebra K L]
variable [NumberField L]
variable [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]

theorem GroundTheory.Global.infiniteLocalSymbol_eq_one_iff (v : InfinitePlace K) :
    infiniteLocalSymbol L v = 1 ↔ v.IsUnramifiedIn L := by sorry
