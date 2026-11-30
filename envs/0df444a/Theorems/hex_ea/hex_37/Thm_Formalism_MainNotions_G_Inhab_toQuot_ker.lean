-- Prove2me | Theorems.hex_ea.hex_37.Thm_Formalism_MainNotions_G_Inhab_toQuot_ker
-- name    : Formalism.MainNotions.G.Inhab.toQuot_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T09:56:43.5631+00:00
-- url     : https://prove2.me/theorems/ea37ff95-f5a7-4bf5-a48b-9ee0488c6eb1
-- title:
--   Inhab: to Quot ker
-- statement:
--   The Inhab construction uses the to Quot ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/DataLPb.lean#L49-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/DataLPb.lean#L49-L69

import Definitions.hex_6c.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLoc
import Definitions.hex_64.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}

theorem Formalism.MainNotions.G.Inhab.toQuot_ker (h : HidaSetting p n' W Qq O Kf ι σ j w) (a : ℤ) :
    LinearMap.ker (toQuot W (Qq := Qq) p a) = Ideal.span {(p : W)} := by sorry
