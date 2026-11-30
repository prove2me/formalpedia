-- Prove2me | Theorems.hex_dd.hex_b4.Thm_Formalism_MainNotions_G_Inhab_example_function_module_eq_span
-- name    : Formalism.MainNotions.G.Inhab.example_function_module_eq_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:28:00.258509+00:00
-- url     : https://prove2.me/theorems/ddb48ad9-dc7e-537c-a27f-b2e44be94b34
-- title:
--   Inhab: example function module eq span
-- statement:
--   The Inhab construction uses the example function module eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/ExampleFunctionModuleEqSpan.lean#L66-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/ExampleFunctionModuleEqSpan.lean#L66-L83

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

theorem Formalism.MainNotions.G.Inhab.example_function_module_eq_span (h : HidaSetting p n' W Qq O Kf ι σ j w) (Hv : (places1 h).Tup → Submodule O (places1 h).Xsp)
    (h1 : ∀ L, (1 : (places1 h).Xsp) ∈ Hv L)
    (h2 : ∀ L, (places1 h).IsLatTup L → Hv L ≤ Submodule.span O {1}) :
    (gat1 h).funMod Hv = Submodule.span (gat1 h).O {oneG h} := by sorry
