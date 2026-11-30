-- Prove2me | Theorems.hex_f7.hex_d4.Thm_Formalism_MainNotions_G_Inhab_example_rank_one_sandwich
-- name    : Formalism.MainNotions.G.Inhab.example_rank_one_sandwich
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:41:17.847947+00:00
-- url     : https://prove2.me/theorems/f7d4a7b0-640f-5718-b717-549b5d42d1a7
-- title:
--   Inhab: example rank one sandwich
-- statement:
--   The Inhab construction uses the example rank one sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/ExampleFunctionModuleEqSpan.lean#L105-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/ExampleFunctionModuleEqSpan.lean#L105-L115

import Definitions.hex_8d.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataRank
import Definitions.hex_ee.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExampleFunctionModuleEqSpan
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}

theorem Formalism.MainNotions.G.Inhab.example_rank_one_sandwich (h : HidaSetting p n' W Qq O Kf ι σ j w) :
    (gat1 h).M = (gat1 h).Mna ∧ (gat1 h).d = 1 ∧ (gat1 h).dna = 1 ∧ (gat1 h).Sandwich := by sorry
