-- Prove2me | Theorems.hex_fc.hex_f8.Thm_LateralTheory_E_LineExPf_LineEx_of
-- name    : LateralTheory.E.LineExPf.LineEx_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:00:22.31872+00:00
-- url     : https://prove2.me/theorems/fcf8362d-5938-57cb-a9b8-edb4a85be97f
-- title:
--   Line Ex Pf: Line Ex of
-- statement:
--   The Line Ex Pf construction uses the Line Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineExPf.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineExPf.lean#L46-L50

import Definitions.hex_a3.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_ChowLCut
import Definitions.hex_1e.hex_d1.Def_Development_EtaleCohomology_EtaleSheaves_LineExPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.LineExPf
attribute [local instance] MvPolynomial.gradedAlgebra

theorem LateralTheory.E.LineExPf.LineEx_of : LateralTheory.E.ChowLCut.LineEx := by sorry
