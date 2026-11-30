-- Prove2me | Theorems.hex_f9.hex_eb.Thm_DiscreteGroups_sglob_DzFp_exists_descent
-- name    : DiscreteGroups.sglob.DzFp.exists_descent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:52:35.407919+00:00
-- url     : https://prove2.me/theorems/f9eb2f1a-3abf-5530-85d0-ec28f6d34b0e
-- title:
--   Dz Fp: exists descent
-- statement:
--   The Dz Fp construction uses the exists descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L179-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L179-L190

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {k : Type} [Field k]

theorem DiscreteGroups.sglob.DzFp.exists_descent {k' : ℕ} (π : Equiv.Perm (Fin (k' + 1))) (h : π ≠ 1) :
    ∃ i : Fin k', π i.succ < π i.castSucc := by sorry
