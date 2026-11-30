-- Prove2me | Theorems.hex_fd.hex_c6.Thm_LateralTheory_E_ImageInPf_Core_of
-- name    : LateralTheory.E.ImageInPf.Core_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:31:45.072575+00:00
-- url     : https://prove2.me/theorems/fdc66ff3-1a21-5487-8138-09a42907a2ac
-- title:
--   Image In Pf: Core of
-- statement:
--   The Image In Pf construction uses the Core of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ImageInPf.lean#L207-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ImageInPf.lean#L207-L236

import Definitions.hex_f5.hex_9a.Def_Development_EtaleCohomology_EtaleSheaves_IsClosedImmersionOfCover
import Definitions.hex_b0.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_ImageInPf
import Theorems.hex_45.hex_12.Thm_LateralTheory_E_CorePf2_Core_of
import Theorems.hex_01.hex_ff.Thm_LateralTheory_E_CorePf_Core_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.ImageInPf

theorem LateralTheory.E.ImageInPf.Core_of : LateralTheory.E.ChowGraphCut.Core := by sorry
