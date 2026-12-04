-- Prove2me | Theorems.hex_e2.hex_10.Thm_DiscreteGroups_sglob_DzFe_cyc_conj_apply
-- name    : DiscreteGroups.sglob.DzFe.cyc_conj_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:34:18.988254+00:00
-- url     : https://prove2.me/theorems/e2101a27-8540-5f6b-a970-44eec3bce00e
-- title:
--   Dz Fe: cyc conj apply
-- statement:
--   The Dz Fe construction uses the cyc conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeCyc.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeCyc.lean#L50-L53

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

theorem DiscreteGroups.sglob.DzFe.cyc_conj_apply {n : ℕ} (M : GL (Fin n) (ZMod g)) (i l : Fin n) :
    ((cyc g n * M * (cyc g n)⁻¹ : GL (Fin n) (ZMod g)) : Matrix (Fin n) (Fin n) (ZMod g)) i l =
      (M : Matrix (Fin n) (Fin n) (ZMod g)) ((finRotate n)⁻¹ i) ((finRotate n)⁻¹ l) := by sorry
