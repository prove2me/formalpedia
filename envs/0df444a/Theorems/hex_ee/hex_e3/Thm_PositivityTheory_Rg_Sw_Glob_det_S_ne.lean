-- Prove2me | Theorems.hex_ee.hex_e3.Thm_PositivityTheory_Rg_Sw_Glob_det_S_ne
-- name    : PositivityTheory.Rg.Sw.Glob.det_S_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:18:07.71716+00:00
-- url     : https://prove2.me/theorems/eee331d0-7b61-5b4b-a10b-1b7db670968c
-- title:
--   Glob: det S ne
-- statement:
--   The Glob construction uses the det S ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/SplitB.lean#L35-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/SplitB.lean#L35-L52

import Definitions.hex_18.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobData
import Definitions.hex_c8.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SplitB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.det_S_ne {A B C Dm : Matrix (Fin n) (Fin n) ℂ} (h : A * Dmᴴ - B * Cᴴ = 1) :
    (C * Cᴴ + Dm * Dmᴴ).det ≠ 0 := by sorry
