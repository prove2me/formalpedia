-- Prove2me | Theorems.hex_dc.hex_40.Thm_PositivityTheory_rg_gu_whit_whitRankIrr
-- name    : PositivityTheory.rg.gu.whit.whitRankIrr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:14:53.36076+00:00
-- url     : https://prove2.me/theorems/dc4017c3-5bf4-59d1-8e84-15d5372558ae
-- title:
--   whit: whit Rank Irr
-- statement:
--   The whit construction uses the whit Rank Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/WhittakerCuspidal/WhitCuspOfSegCuspGeneric.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/WhittakerCuspidal/WhitCuspOfSegCuspGeneric.lean#L18-L19

import Mathlib
import Definitions.hex_48.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_WhitLeOneOfDict
import Definitions.hex_0d.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_UnipBEqUnipotent
import Definitions.hex_9a.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_RankDual
import Definitions.hex_9b.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_WhitCuspOfSegCuspGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open PositivityTheory PositivityTheory.rg PositivityTheory.rg.gu PositivityTheory.rg.gu.whit
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.rg.gu.whit.whitRankIrr : GlobalTheory.BZSeg.WhitRankIrr k := by sorry
