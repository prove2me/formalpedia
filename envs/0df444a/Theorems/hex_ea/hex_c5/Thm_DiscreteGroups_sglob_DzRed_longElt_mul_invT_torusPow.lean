-- Prove2me | Theorems.hex_ea.hex_c5.Thm_DiscreteGroups_sglob_DzRed_longElt_mul_invT_torusPow
-- name    : DiscreteGroups.sglob.DzRed.longElt_mul_invT_torusPow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:30:02.68293+00:00
-- url     : https://prove2.me/theorems/eac52c0f-befc-5a45-b0b7-a110a7459e52
-- title:
--   Dz Red: long Elt mul inv T torus Pow
-- statement:
--   The Dz Red construction uses the long Elt mul inv T torus Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedMat.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedMat.lean#L22-L31

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_15.hex_a3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedSupp
import Definitions.hex_6d.hex_5f.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GroundTheory.Automorphic
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem DiscreteGroups.sglob.DzRed.longElt_mul_invT_torusPow {n : ℕ} (D : Fin n → ℤ) :
    longElt n K * GlobalTheory.CuspRep.invT n K (Iwasawa.torusPow K n D) =
      Iwasawa.torusPow K n (fun j => -D j.rev) * longElt n K := by sorry
