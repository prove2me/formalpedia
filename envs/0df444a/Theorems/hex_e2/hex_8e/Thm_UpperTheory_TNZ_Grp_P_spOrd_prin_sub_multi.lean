-- Prove2me | Theorems.hex_e2.hex_8e.Thm_UpperTheory_TNZ_Grp_P_spOrd_prin_sub_multi
-- name    : UpperTheory.TNZ.Grp.P_spOrd.prin_sub_multi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:57:07.592953+00:00
-- url     : https://prove2.me/theorems/e28e20d1-9ea3-5c98-9409-0c5603a70319
-- title:
--   P sp Ord: prin sub multi
-- statement:
--   The P sp Ord construction uses the prin sub multi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpOrd.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpOrd.lean#L34-L39

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_94.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientUnramPrinSeriesOfHasSupport
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrincipalSeriesSubquotientOfCharacters
import Definitions.hex_28.hex_01.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpOrd
import Theorems.hex_83.hex_f4.Thm_GlobalTheory_UnRep_FullReps_sum_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.P_spOrd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.TNZ.Grp.P_spOrd.prin_sub_multi {n : ℕ} (χ : Fin n → kˣ →* ℂˣ) :
    IsSubquotient (prinSeries χ)
      (multiProd (stdBlocks (fun _ : Fin n => 1) (sum_one n)) fun i => detRep (Fin 1) (χ i)) := by sorry
