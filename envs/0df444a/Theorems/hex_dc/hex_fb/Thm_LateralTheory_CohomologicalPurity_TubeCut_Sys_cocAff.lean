-- Prove2me | Theorems.hex_dc.hex_fb.Thm_LateralTheory_CohomologicalPurity_TubeCut_Sys_cocAff
-- name    : LateralTheory.CohomologicalPurity.TubeCut.Sys.cocAff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:33:47.672927+00:00
-- url     : https://prove2.me/theorems/dcfb0baa-8940-5f29-b499-268533cde631
-- title:
--   Sys: coc Aff
-- statement:
--   The Sys construction uses the coc Aff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTubeCut.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTubeCut.lean#L68-L69

import Definitions.hex_31.hex_b3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCutHoc
import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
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
attribute [instance] Sys.ord
variable {d : ℕ}

theorem LateralTheory.CohomologicalPurity.TubeCut.Sys.cocAff {P : SP d} (S : Sys P) : Coc (S.aff ⋙ yoneda) fun j => yoneda.map (S.V j).2.fromSpec := by sorry
