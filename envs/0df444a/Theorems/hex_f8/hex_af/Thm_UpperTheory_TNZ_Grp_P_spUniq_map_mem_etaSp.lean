-- Prove2me | Theorems.hex_f8.hex_af.Thm_UpperTheory_TNZ_Grp_P_spUniq_map_mem_etaSp
-- name    : UpperTheory.TNZ.Grp.P_spUniq.map_mem_etaSp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:59:31.230282+00:00
-- url     : https://prove2.me/theorems/f8af0f10-6f4b-57a3-8a52-e64f6080c257
-- title:
--   P sp Uniq: map mem eta Sp
-- statement:
--   The P sp Uniq construction uses the map mem eta Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpUniq.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpUniq.lean#L54-L59

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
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
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_spUniq
variable {n : ℕ} (G : Grp k n)
variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem UpperTheory.TNZ.Grp.P_spUniq.map_mem_etaSp {W' : Type} [AddCommGroup W'] [Module ℂ W'] {ρ : Representation ℂ (LG G) W}
    {ρ' : Representation ℂ (LG G) W'} (F : ρ.IntertwiningMap ρ') {w : W} (hw : w ∈ G.etaSp ρ) :
    F w ∈ G.etaSp ρ' := by sorry
