-- Prove2me | Theorems.hex_ea.hex_91.Thm_GlobalTheory_CNorm_hasseNormPrinciple_cyclic_of_finrank
-- name    : GlobalTheory.CNorm.hasseNormPrinciple_cyclic_of_finrank
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:31:02.372381+00:00
-- url     : https://prove2.me/theorems/ea91fe6a-f9c4-5338-86e0-f6e7ab9bbc5a
-- title:
--   CNorm: hasse Norm Principle cyclic of finrank
-- statement:
--   The CNorm construction uses the hasse Norm Principle cyclic of finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/HasseNormPrincipleOfIsCyclic.lean#L25-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/HasseNormPrincipleOfIsCyclic.lean#L25-L64

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_9f.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NpOfOddPrimeDegreeStatement
import Definitions.hex_5d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NpOfFinrankTwoStatement
import Definitions.hex_06.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormPrincipleOfCyclicTowerStatement
import Definitions.hex_90.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormPrincipleOfIsCyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.hasseNormPrinciple_cyclic_of_finrank (n : ℕ) : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E], Module.finrank F E = n → IsGalois F E → IsCyclic (E ≃ₐ[F] E) → NP F E := by sorry
