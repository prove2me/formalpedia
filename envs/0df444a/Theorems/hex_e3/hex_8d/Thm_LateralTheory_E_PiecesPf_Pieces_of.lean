-- Prove2me | Theorems.hex_e3.hex_8d.Thm_LateralTheory_E_PiecesPf_Pieces_of
-- name    : LateralTheory.E.PiecesPf.Pieces_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:58:15.243487+00:00
-- url     : https://prove2.me/theorems/e38d3e97-a872-5407-b305-a9a162173b50
-- title:
--   Pieces Pf: Pieces of
-- statement:
--   The Pieces Pf construction uses the Pieces of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PiecesPf.lean#L42-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PiecesPf.lean#L42-L62

import Definitions.hex_5f.hex_b0.Def_Development_EtaleCohomology_EtaleSheaves_FinEtSectionPf
import Definitions.hex_92.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_PiecesPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.PiecesPf

theorem LateralTheory.E.PiecesPf.Pieces_of (hL : LateralTheory.E.t_E1Cut.EtLift) (hA : LateralTheory.E.t_E1Cut.EtAIC) :
    LateralTheory.E.FinEtSectionPf.Pieces := by sorry
