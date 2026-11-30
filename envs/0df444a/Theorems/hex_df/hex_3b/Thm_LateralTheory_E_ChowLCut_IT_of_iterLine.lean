-- Prove2me | Theorems.hex_df.hex_3b.Thm_LateralTheory_E_ChowLCut_IT_of_iterLine
-- name    : LateralTheory.E.ChowLCut.IT_of_iterLine
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:57.511535+00:00
-- url     : https://prove2.me/theorems/df3b939b-7f63-5809-8f25-3e4ed1dd1fe1
-- title:
--   Chow LCut: IT of iter Line
-- statement:
--   The Chow LCut construction uses the IT of iter Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChowLCut.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChowLCut.lean#L12-L19

import Definitions.hex_63.hex_bc.Def_Development_EtaleCohomology_EtaleSheaves_ChowCut
import Definitions.hex_a3.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_ChowLCut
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
open LateralTheory LateralTheory.E LateralTheory.E.ChowLCut

theorem LateralTheory.E.ChowLCut.IT_of_iterLine {S Y : Scheme.{0}} {k : Y ⟶ S} (hk : IterLine k) :
    ∀ {X : Scheme.{0}} (u : X ⟶ Y), IsIntegralHom u → IT (u ≫ k) := by sorry
