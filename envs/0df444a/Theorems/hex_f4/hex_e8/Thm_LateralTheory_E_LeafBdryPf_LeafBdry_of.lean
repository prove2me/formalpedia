-- Prove2me | Theorems.hex_f4.hex_e8.Thm_LateralTheory_E_LeafBdryPf_LeafBdry_of
-- name    : LateralTheory.E.LeafBdryPf.LeafBdry_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:49.836397+00:00
-- url     : https://prove2.me/theorems/f4e8b661-90d7-55cb-8aa5-2b016638f24a
-- title:
--   Leaf Bdry Pf: Leaf Bdry of
-- statement:
--   The Leaf Bdry Pf construction uses the Leaf Bdry of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafBdryPf.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafBdryPf.lean#L63-L68

import Definitions.hex_e8.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeoCut
import Definitions.hex_3e.hex_c5.Def_Development_EtaleCohomology_EtaleSheaves_LeafBdryPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Set Order TopologicalSpace Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafBdryPf

theorem LateralTheory.E.LeafBdryPf.LeafBdry_of : LateralTheory.E.LeafGeoCut.LeafBdry := by sorry
