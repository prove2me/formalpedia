-- Prove2me | Theorems.hex_ed.hex_63.Thm_LateralTheory_DivDb_GradePf_adX_apply
-- name    : LateralTheory.DivDb.GradePf.adX_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:49:39.471511+00:00
-- url     : https://prove2.me/theorems/ed630d80-db9c-5886-a613-7aa174fc39e3
-- title:
--   Grade Pf: ad X apply
-- statement:
--   The Grade Pf construction uses the ad X apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/GradePf.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/GradePf.lean#L12-L13

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_8e.hex_3e.Def_Development_EtaleCohomology_DivisorCycles_GradePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.GradePf
variable {C : Type} [Field C] {N n : ℕ}

theorem LateralTheory.DivDb.GradePf.adX_apply (X Y : Mat C N) : adX X Y = X * Y - Y * X := by sorry
