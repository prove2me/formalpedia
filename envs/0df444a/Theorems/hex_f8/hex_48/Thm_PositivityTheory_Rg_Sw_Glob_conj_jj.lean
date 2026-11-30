-- Prove2me | Theorems.hex_f8.hex_48.Thm_PositivityTheory_Rg_Sw_Glob_conj_jj
-- name    : PositivityTheory.Rg.Sw.Glob.conj_jj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:44:05.180833+00:00
-- url     : https://prove2.me/theorems/f8481a8c-f185-5b4f-b353-b60f3a50a04b
-- title:
--   Glob: conj jj
-- statement:
--   The Glob construction uses the conj jj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/SplitB.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/SplitB.lean#L17-L25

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

theorem PositivityTheory.Rg.Sw.Glob.conj_jj {Y : M2 n} (hU : IsUnit Y) (hG : Yᴴ * JJ n * Y = JJ n) : Y * JJ n * Yᴴ = JJ n := by sorry
