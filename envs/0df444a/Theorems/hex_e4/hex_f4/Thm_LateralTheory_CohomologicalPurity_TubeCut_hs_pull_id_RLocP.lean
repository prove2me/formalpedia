-- Prove2me | Theorems.hex_e4.hex_f4.Thm_LateralTheory_CohomologicalPurity_TubeCut_hs_pull_id_RLocP
-- name    : LateralTheory.CohomologicalPurity.TubeCut.hs_pull_id_RLocP
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:52:05.098776+00:00
-- url     : https://prove2.me/theorems/e4f42f02-9e7f-5d5e-a9f7-a3179c384d8f
-- title:
--   Tube Cut: hs pull id RLoc P
-- statement:
--   The Tube Cut construction uses the hs pull id RLoc P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocPrdPfX.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocPrdPfX.lean#L17-L22

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_15.hex_a5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocPrdPfX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.hs_pull_id_RLocP (q : ℕ) (P : Arrow Spc) (n i : ℤ) (x : Hs q P n i) : Hs.pull q (𝟙 P) n i x = x := by sorry
