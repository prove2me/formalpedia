-- Prove2me | Theorems.hex_e5.hex_57.Thm_LateralTheory_E_IterBCPf_iterLine_of_isPullback
-- name    : LateralTheory.E.IterBCPf.iterLine_of_isPullback
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:11.476273+00:00
-- url     : https://prove2.me/theorems/e5571ef2-e209-5a5c-a04e-4cc12b72d44f
-- title:
--   Iter BCPf: iter Line of is Pullback
-- statement:
--   The Iter BCPf construction uses the iter Line of is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IterBCPf.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IterBCPf.lean#L8-L23

import Definitions.hex_a3.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_ChowLCut
import Definitions.hex_42.hex_01.Def_Development_EtaleCohomology_EtaleSheaves_IterBCPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.ChowLCut
open LateralTheory LateralTheory.E LateralTheory.E.IterBCPf

theorem LateralTheory.E.IterBCPf.iterLine_of_isPullback {S P : Scheme.{0}} {q : P ⟶ S} (hq : IterLine q) :
    ∀ {X P' : Scheme.{0}} {a : P' ⟶ P} {q' : P' ⟶ X} {g : X ⟶ S}, IsPullback a q' q g → IterLine q' := by sorry
