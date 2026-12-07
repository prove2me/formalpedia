-- Prove2me | Theorems.hex_df.hex_24.Thm_UpperTheory_V_TR_SS_mem_iSup_of_zero
-- name    : UpperTheory.V.TR.SS.mem_iSup_of_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:30.094589+00:00
-- url     : https://prove2.me/theorems/df24838e-d7aa-588c-93ee-0bae0e26fcf5
-- title:
--   SS: mem i Sup of zero
-- statement:
--   The SS construction uses the mem i Sup of zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalTwists/Reduce.lean#L101-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalTwists/Reduce.lean#L101-L106

import Mathlib
import Definitions.hex_04.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CuspSemisimpleReal
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_05.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalTwists_Reduce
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
open NumberField Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.Mem.Chr.CharModel
open UpperTheory UpperTheory.V UpperTheory.V.TR UpperTheory.V.TR.SS
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {a : ℕ}

theorem UpperTheory.V.TR.SS.mem_iSup_of_zero (h : ZeroCompl F a) {φ : Sm F a} (h1 : IsCuspForm φ) (h2 : lie F a (oneL F a) φ = 0) :
    φ ∈ ⨆ π : CuspSub F a, π.V := by sorry
