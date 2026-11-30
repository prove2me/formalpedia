-- Prove2me | Theorems.hex_f7.hex_75.Thm_GlobalTheory_LoopC_FrameDiff_mem_perpE_iff
-- name    : GlobalTheory.LoopC.FrameDiff.mem_perpE_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:38:51.616948+00:00
-- url     : https://prove2.me/theorems/f775bc0d-adc6-5974-9414-edceeaa9bd7d
-- title:
--   Frame Diff: mem perp E iff
-- statement:
--   The Frame Diff construction uses the mem perp E iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FramesSameGramDifferBySkewSolution.lean#L92-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FramesSameGramDifferBySkewSolution.lean#L92-L94

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_3d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesSameGramDifferBySkewSolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrameDiff

theorem GlobalTheory.LoopC.FrameDiff.mem_perpE_iff (D : D7) (P : LatW D) (w : (D.sp.X 0).V) :
    w ∈ perpE D P ↔ ∀ p ∈ P, (D.sp.X 0).hT p w = 0 := by sorry
