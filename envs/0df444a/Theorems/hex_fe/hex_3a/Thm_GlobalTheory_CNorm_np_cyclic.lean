-- Prove2me | Theorems.hex_fe.hex_3a.Thm_GlobalTheory_CNorm_np_cyclic
-- name    : GlobalTheory.CNorm.np_cyclic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:50:59.553141+00:00
-- url     : https://prove2.me/theorems/fe3a4fcd-6e57-4b19-a3a1-38f4ccf32c23
-- title:
--   CNorm: np cyclic
-- statement:
--   The CNorm construction uses the np cyclic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/HasseNormPrincipleOfIsCyclic.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/HasseNormPrincipleOfIsCyclic.lean#L66-L68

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

theorem GlobalTheory.CNorm.np_cyclic : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E], IsGalois F E → IsCyclic (E ≃ₐ[F] E) → NP F E := by sorry
