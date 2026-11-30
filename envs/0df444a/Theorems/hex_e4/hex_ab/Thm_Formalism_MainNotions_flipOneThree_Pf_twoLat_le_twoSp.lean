-- Prove2me | Theorems.hex_e4.hex_ab.Thm_Formalism_MainNotions_flipOneThree_Pf_twoLat_le_twoSp
-- name    : Formalism.MainNotions.flipOneThree.Pf.twoLat_le_twoSp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:33:37.089444+00:00
-- url     : https://prove2.me/theorems/e4abf627-c3a6-5a42-82a7-68264f413905
-- title:
--   Pf: two Lat le two Sp
-- statement:
--   The Pf construction uses the two Lat le two Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TwoLatLeTwoSp.lean#L26-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TwoLatLeTwoSp.lean#L26-L45

import Definitions.hex_82.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DeltaPsiH
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_b2.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoLatLeTwoSp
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.twoLat_le_twoSp {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] (m P Q : ℕ)
    (Λ : Submodule O (Fin (m + 1) → Kf)) (hΛ : IsLattice O Λ) :
    ∀ x ∈ twoLat O m P Q Λ, x ∈ twoSp Kf m P Q := by sorry
