-- Prove2me | Theorems.hex_fc.hex_7c.Thm_Formalism_L2_G_Pend_unit_mul_zpow_congr_zpow
-- name    : Formalism.L2.G.Pend.unit_mul_zpow_congr_zpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:17:48.998467+00:00
-- url     : https://prove2.me/theorems/fc7c106a-81e6-51bb-ab57-503289dbc24b
-- title:
--   Pend: unit mul zpow congr zpow
-- statement:
--   The Pend construction uses the unit mul zpow congr zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetOfColSpanEq.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetOfColSpanEq.lean#L48-L52

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable (W : Type) {Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
variable {W}

theorem Formalism.L2.G.Pend.unit_mul_zpow_congr_zpow [IsDomain W] [IsFractionRing W Qq] {p : ℕ} (hp : Irreducible (p : W)) {n n' : ℤ} {u u' : Wˣ}
    (h : algebraMap W Qq u * (p : Qq) ^ n = algebraMap W Qq u' * (p : Qq) ^ n') : n = n' := by sorry
