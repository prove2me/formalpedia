-- Prove2me | Theorems.hex_ee.hex_d9.Thm_DiscreteGroups_sglob_DzFp_longElt_eq_permGL
-- name    : DiscreteGroups.sglob.DzFp.longElt_eq_permGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:52:00.55599+00:00
-- url     : https://prove2.me/theorems/eed930df-148f-5fbc-92c7-4a20d0fd9718
-- title:
--   Dz Fp: long Elt eq perm GL
-- statement:
--   The Dz Fp construction uses the long Elt eq perm GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L168-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L168-L171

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

theorem DiscreteGroups.sglob.DzFp.longElt_eq_permGL (n : ℕ) : longElt n k = GroundTheory.Automorphic.permGL k Fin.revPerm := by sorry
