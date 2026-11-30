-- Prove2me | Theorems.hex_e3.hex_69.Thm_Formalism_MainNotions_flipOneThree_Pf_isUnit_det_of_one_add
-- name    : Formalism.MainNotions.flipOneThree.Pf.isUnit_det_of_one_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:00:28.235136+00:00
-- url     : https://prove2.me/theorems/e3694339-e721-5523-bca5-293b13718068
-- title:
--   Pf: is Unit det of one add
-- statement:
--   The Pf construction uses the is Unit det of one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsUnitDetOfOneAdd.lean#L59-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsUnitDetOfOneAdd.lean#L59-L71

import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Definitions.hex_a4.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsUnitDetOfOneAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.isUnit_det_of_one_add {O : Type*} [CommRing O] [IsLocalRing O] {M : ℕ} (P : Matrix (Fin M) (Fin M) O)
    (h : ∀ i l, P i l - (1 : Matrix (Fin M) (Fin M) O) i l ∈ IsLocalRing.maximalIdeal O) : IsUnit P.det := by sorry
