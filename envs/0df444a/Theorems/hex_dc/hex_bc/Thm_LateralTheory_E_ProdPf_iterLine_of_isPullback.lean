-- Prove2me | Theorems.hex_dc.hex_bc.Thm_LateralTheory_E_ProdPf_iterLine_of_isPullback
-- name    : LateralTheory.E.ProdPf.iterLine_of_isPullback
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:03:01.654442+00:00
-- url     : https://prove2.me/theorems/dcbc9213-79eb-596f-bdba-0c13136c66ca
-- title:
--   Prod Pf: iter Line of is Pullback
-- statement:
--   The Prod Pf construction uses the iter Line of is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProdPf.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProdPf.lean#L8-L30

import Definitions.hex_a6.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_ChowGraphCut
import Definitions.hex_01.hex_7a.Def_Development_EtaleCohomology_EtaleSheaves_ProdPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.ChowLCut LateralTheory.E.ChowGraphCut
open LateralTheory LateralTheory.E LateralTheory.E.ProdPf

theorem LateralTheory.E.ProdPf.iterLine_of_isPullback {S P : Scheme.{0}} {q : P ⟶ S} (hq : IterLine q) :
    ∀ {X P' : Scheme.{0}} (g : X ⟶ S) (a : P' ⟶ P) (q' : P' ⟶ X), IsPullback a q' q g → IterLine q' := by sorry
