-- Prove2me | Theorems.hex_fd.hex_4c.Thm_DiscreteGroups_sglob_DzFe_conj_apply
-- name    : DiscreteGroups.sglob.DzFe.conj_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:29:58.605891+00:00
-- url     : https://prove2.me/theorems/fd4ca411-bb3e-5817-b15b-2e25d6938f23
-- title:
--   Dz Fe: conj apply
-- statement:
--   The Dz Fe construction uses the conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeCyc.lean#L55-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeCyc.lean#L55-L64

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

theorem DiscreteGroups.sglob.DzFe.conj_apply {n : ℕ} (k : ℕ) (M : GL (Fin n) (ZMod g)) (i l : Fin n) :
    ((cyc g n ^ k * M * (cyc g n ^ k)⁻¹ : GL (Fin n) (ZMod g)) : Matrix (Fin n) (Fin n) (ZMod g)) i l =
      (M : Matrix (Fin n) (Fin n) (ZMod g)) ((finRotate n ^ k)⁻¹ i) ((finRotate n ^ k)⁻¹ l) := by sorry
