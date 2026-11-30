-- Prove2me | Theorems.hex_ed.hex_32.Thm_PositivityTheory_Exh_nxt_not_mem
-- name    : PositivityTheory.Exh.nxt_not_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:02:30.998912+00:00
-- url     : https://prove2.me/theorems/ed32d1b3-9691-5d5c-bb50-f8289cdd5b4e
-- title:
--   Exh: nxt not mem
-- statement:
--   The Exh construction uses the nxt not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/JuxtWords.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/JuxtWords.lean#L25-L31

import Definitions.hex_cc.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtDefs
import Definitions.hex_71.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistInjectiveStatement
import Definitions.hex_1b.hex_c2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtWords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
open PositivityTheory PositivityTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Exh.nxt_not_mem (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (Δ : Segment k) : nxt Δ ∉ decW Δ := by sorry
