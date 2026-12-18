-- Prove2me | Theorems.hex_ef.hex_05.Thm_UpperTheory_TNZ_Grp_P_exGrp_cond_div_ultra
-- name    : UpperTheory.TNZ.Grp.P_exGrp.cond_div_ultra
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:25:13.755578+00:00
-- url     : https://prove2.me/theorems/ef05c988-a472-58da-b3b4-6259920e22fa
-- title:
--   P ex Grp: cond div ultra
-- statement:
--   The P ex Grp construction uses the cond div ultra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PExGrp.lean#L178-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PExGrp.lean#L178-L192

import Definitions.hex_ec.hex_7b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CJDefs
import Definitions.hex_71.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PExGrp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3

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
open UpperTheory UpperTheory.TNZ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_exGrp

theorem UpperTheory.TNZ.Grp.P_exGrp.cond_div_ultra (ψ φ ξ : 𝒪[k]ˣ →* ℂˣ) (h1 : (Lv ψ).Nonempty) (h2 : (Lv φ).Nonempty) (h3 : (Lv ξ).Nonempty) :
    cond (ψ / ξ) ≤ max (cond (ψ / φ)) (cond (φ / ξ)) := by sorry
