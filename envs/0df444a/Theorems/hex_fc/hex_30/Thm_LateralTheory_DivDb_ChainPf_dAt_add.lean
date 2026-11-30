-- Prove2me | Theorems.hex_fc.hex_30.Thm_LateralTheory_DivDb_ChainPf_dAt_add
-- name    : LateralTheory.DivDb.ChainPf.dAt_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:50:27.438138+00:00
-- url     : https://prove2.me/theorems/fc307f60-68ad-5c09-ac75-5d98b2a720ec
-- title:
--   Chain Pf: d At add
-- statement:
--   The Chain Pf construction uses the d At add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ChainPf.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ChainPf.lean#L39-L40

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ChainPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N M : ℕ}

theorem LateralTheory.DivDb.ChainPf.dAt_add (f g : MP C N) (x Y : Mat C N) : dAt (f + g) x Y = dAt f x Y + dAt g x Y := by sorry
