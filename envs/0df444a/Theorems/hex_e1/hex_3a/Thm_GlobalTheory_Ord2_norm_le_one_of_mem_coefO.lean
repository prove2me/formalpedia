-- Prove2me | Theorems.hex_e1.hex_3a.Thm_GlobalTheory_Ord2_norm_le_one_of_mem_coefO
-- name    : GlobalTheory.Ord2.norm_le_one_of_mem_coefO
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T10:02:08.287669+00:00
-- url     : https://prove2.me/theorems/e13a652c-a093-5057-a0fb-2f4a1913bc0c
-- title:
--   Ord2: norm le one of mem coef O
-- statement:
--   The Ord2 construction uses the norm le one of mem coef O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemIntegersOfNormLeOne.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemIntegersOfNormLeOne.lean#L22-L24

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_b9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffNormLeOne
import Definitions.hex_f4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemIntegersOfNormLeOne
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2

theorem GlobalTheory.Ord2.norm_le_one_of_mem_coefO {l : ℕ} [Fact l.Prime] (c : Coef l) (a : c.O) :
    ‖(a : PadicAlgCl l)‖ ≤ 1 := by sorry
