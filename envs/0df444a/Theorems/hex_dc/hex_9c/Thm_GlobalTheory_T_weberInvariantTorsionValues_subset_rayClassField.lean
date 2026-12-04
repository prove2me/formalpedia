-- Prove2me | Theorems.hex_dc.hex_9c.Thm_GlobalTheory_T_weberInvariantTorsionValues_subset_rayClassField
-- name    : GlobalTheory.T.weberInvariantTorsionValues_subset_rayClassField
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:19:58.480735+00:00
-- url     : https://prove2.me/theorems/dc9ccb9c-face-54be-98d6-a0ae9db54dc2
-- title:
--   T: weber Invariant Torsion Values subset ray Class Field
-- statement:
--   The T construction uses the weber Invariant Torsion Values subset ray Class Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeberInvariantTorsionValuesSubsetRayClassFieldStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeberInvariantTorsionValuesSubsetRayClassFieldStatement.lean#L8-L9

import Mathlib
import Definitions.hex_5e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberInvariantTorsionValuesSubsetRayClassField
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_75.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberInvariantTorsionValuesSubsetRayClassFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weberInvariantTorsionValues_subset_rayClassField : ∀ (K : IntermediateField ℚ ℂ) [NumberField K] [IsTotallyComplex K], Module.finrank ℚ K = 2 → discr K < -4 → ∀ L : PeriodPair, (∀ z, z ∈ L.lattice ↔ ∃ a : 𝓞 K, ((a : K) : ℂ) = z) → ∀ n : ℕ, 3 ≤ n → ∀ (R : IntermediateField K ℂ) [NumberField R] [IsAbelianGalois K R], IsRay R (Ideal.span {(n : 𝓞 K)}) → weberSet L n ⊆ R := by sorry
