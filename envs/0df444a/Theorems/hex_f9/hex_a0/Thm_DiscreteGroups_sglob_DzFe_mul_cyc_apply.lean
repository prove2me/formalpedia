-- Prove2me | Theorems.hex_f9.hex_a0.Thm_DiscreteGroups_sglob_DzFe_mul_cyc_apply
-- name    : DiscreteGroups.sglob.DzFe.mul_cyc_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:29:01.493657+00:00
-- url     : https://prove2.me/theorems/f9a0dfda-e8e3-5c02-bb3f-f5a56b358049
-- title:
--   Dz Fe: mul cyc apply
-- statement:
--   The Dz Fe construction uses the mul cyc apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeCyc.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeCyc.lean#L40-L48

import Mathlib
import Definitions.hex_c4.hex_9a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCut
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_f9.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCyc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ}

theorem DiscreteGroups.sglob.DzFe.mul_cyc_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod g)) (i l : Fin n) :
    (M * (cyc g n : Matrix (Fin n) (Fin n) (ZMod g))) i l = M i (finRotate n l) := by sorry
