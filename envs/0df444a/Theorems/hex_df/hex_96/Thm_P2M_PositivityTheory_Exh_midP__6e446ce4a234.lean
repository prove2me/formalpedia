-- Prove2me | Theorems.hex_df.hex_96.Thm_P2M_PositivityTheory_Exh_midP__6e446ce4a234
-- name    : P2M_PositivityTheory_Exh_midP__6e446ce4a234
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:55:20.416826+00:00
-- url     : https://prove2.me/theorems/df962d1a-7bd9-594b-84b9-9aee01644b55
-- title:
--   P2 M Positivity Theory Exh mid P  6e446ce4a234: P2 M Positivity Theory Exh mid P  6e446ce4a234
-- statement:
--   The P2 M Positivity Theory Exh mid P  6e446ce4a234 construction uses the P2 M Positivity Theory Exh mid P  6e446ce4a234 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/EmbeddingMiddleFactorTriple.lean#L100-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/EmbeddingMiddleFactorTriple.lean#L100-L110

import Definitions.hex_af.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_CuspEmbP
import Definitions.hex_80.hex_f2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_MidGen
import Definitions.hex_a2.hex_b2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_MidExact
import Definitions.hex_36.hex_1a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_EquivTripleProductOfIso
import Definitions.hex_ad.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_EmbeddingMiddleFactorTriple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.ProdFlatten
open GlobalTheory.LocGL.ProjLine (quot quotMk)
open PositivityTheory PositivityTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

variable (k)

theorem P2M_PositivityTheory_Exh_midP__6e446ce4a234 (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) : MidP k := by sorry

alias «PositivityTheory».«Exh».«midP'» := P2M_PositivityTheory_Exh_midP__6e446ce4a234
