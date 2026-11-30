-- Prove2me | Theorems.hex_e5.hex_55.Thm_Formalism_MainNotions_flipOneThree_Pf_scale_add_le
-- name    : Formalism.MainNotions.flipOneThree.Pf.scale_add_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:06:32.470315+00:00
-- url     : https://prove2.me/theorems/e555d76d-815c-5fc4-8fe6-3e989ee813a7
-- title:
--   Pf: scale add le
-- statement:
--   The Pf construction uses the scale add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeMapsOfFunctorComparison.lean#L89-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeMapsOfFunctorComparison.lean#L89-L96

import Definitions.hex_c8.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoSumBoundOfMapsSplitting
import Definitions.hex_46.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeLatRS
import Definitions.hex_c2.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeMapsOfFunctorComparison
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {O Kf V : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V] [Module Kf V] [Module O V]
  [IsScalarTower O Kf V]

theorem Formalism.MainNotions.flipOneThree.Pf.scale_add_le (w : O) (hw : algebraMap O Kf w ≠ 0) (a d : ℤ) (hd : 0 ≤ d) (M : Submodule O V) :
    scale (algebraMap O Kf w ^ (a + d)) M ≤ scale (algebraMap O Kf w ^ a) M := by sorry
