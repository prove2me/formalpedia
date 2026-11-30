-- Prove2me | Theorems.hex_fd.hex_3f.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_RK_ip_add
-- name    : PositivityTheory.Rg.Sw.AbsSt.Proj.RK.ip_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:12:33.366637+00:00
-- url     : https://prove2.me/theorems/fd3fbcbe-f7c8-54c1-9711-d80e3e96f9e2
-- title:
--   RK: ip add
-- statement:
--   The RK construction uses the ip add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/RepKerP.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/RepKerP.lean#L23-L26

import Mathlib
import Definitions.hex_04.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ProjSt
import Definitions.hex_fd.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RepKerP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Proj
open PositivityTheory.Rg.Sw.AbsSt.Proj.RK
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]

theorem PositivityTheory.Rg.Sw.AbsSt.Proj.RK.ip_add {u w w' : H → ℂ} (hu : Continuous u) (hw : Continuous w) (hw' : Continuous w') :
    ip μ u (fun y => w y + w' y) = ip μ u w + ip μ u w' := by sorry
