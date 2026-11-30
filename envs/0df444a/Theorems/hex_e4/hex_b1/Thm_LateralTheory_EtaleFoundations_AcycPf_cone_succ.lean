-- Prove2me | Theorems.hex_e4.hex_b1.Thm_LateralTheory_EtaleFoundations_AcycPf_cone_succ
-- name    : LateralTheory.EtaleFoundations.AcycPf.cone_succ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:26:40.041142+00:00
-- url     : https://prove2.me/theorems/e4b11cf4-d58e-517b-8798-f385b1357c52
-- title:
--   Acyc Pf: cone succ
-- statement:
--   The Acyc Pf construction uses the cone succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L25-L26

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_40.hex_4f.Def_Development_EtaleCohomology_TateTwists_LeafAcycPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AcycPf

theorem LateralTheory.EtaleFoundations.AcycPf.cone_succ {p N : ℕ} (a : SimplexCategory.mk p ⟶ SimplexCategory.mk N) (j : Fin (p + 1)) :
    (cone a).toOrderHom j.succ = a.toOrderHom j := by sorry

attribute [defeq] LateralTheory.EtaleFoundations.AcycPf.cone_succ
