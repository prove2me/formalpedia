-- Prove2me | Theorems.hex_e7.hex_84.Thm_LateralTheory_EtaleTrace_primLoc_of
-- name    : LateralTheory.EtaleTrace.primLoc_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:42:19.862703+00:00
-- url     : https://prove2.me/theorems/e7840744-5ed5-54a2-a83f-daef682deb8a
-- title:
--   Etale Trace: prim Loc of
-- statement:
--   The Etale Trace construction uses the prim Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TwZeroPf.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TwZeroPf.lean#L14-L30

import Definitions.hex_81.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_TwZeroPfGlue
import Definitions.hex_ae.hex_da.Def_Development_EtaleCohomology_EtaleTrace_TwZeroPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Opposite
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.primLoc_of (hS : PrimSplit) (hL : SplitLoc) : PrimLoc := by sorry
