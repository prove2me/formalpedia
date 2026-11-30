-- Prove2me | Theorems.hex_ed.hex_7b.Thm_Formalism_L2_Pj_locMap_eq_zero
-- name    : Formalism.L2.Pj.locMap_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:44:25.580731+00:00
-- url     : https://prove2.me/theorems/ed7b26aa-bfa0-5b5c-8b7b-078990e4c36b
-- title:
--   Pj: loc Map eq zero
-- statement:
--   The Pj construction uses the loc Map eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SecPtOrd.lean#L120-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SecPtOrd.lean#L120-L123

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_1a.hex_21.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism Formalism.L2 Formalism.L2.Pj
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {A : Type*} [CommRing A] [Algebra O A] {ϖ : O}
variable (ζ : Pts O A) [IsDVRAt ζ]
  {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (F : Type) [Field F] [Algebra V F]
  [IsFractionRing V F] (ι : Loc ζ →+* V)
variable {ζ ι}

theorem Formalism.L2.Pj.locMap_eq_zero {a : ↥(As O A)} (ha : vL ζ a = ⊤) : locMap ζ F ι a = 0 := by sorry
