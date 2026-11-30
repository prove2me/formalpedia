-- Prove2me | Theorems.hex_f7.hex_87.Thm_DiscreteGroups_sglob_DzRed_map_tilde
-- name    : DiscreteGroups.sglob.DzRed.map_tilde
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:24:45.370128+00:00
-- url     : https://prove2.me/theorems/f78751bf-a8e1-5b11-a1f0-a8c915b5bf07
-- title:
--   Dz Red: map tilde
-- statement:
--   The Dz Red construction uses the map tilde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L144-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L144-L146

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
variable {R : Type} [CommRing R]

theorem DiscreteGroups.sglob.DzRed.map_tilde {S : Type} [CommRing S] (f : R →+* S) {n : ℕ} (x : GL (Fin n) R) :
    GeneralLinearGroup.map f (tilde x) = tilde (GeneralLinearGroup.map f x) := by sorry
