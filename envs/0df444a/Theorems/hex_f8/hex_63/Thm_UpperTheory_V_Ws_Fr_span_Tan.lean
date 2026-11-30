-- Prove2me | Theorems.hex_f8.hex_63.Thm_UpperTheory_V_Ws_Fr_span_Tan
-- name    : UpperTheory.V.Ws.Fr.span_Tan
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:35:04.05181+00:00
-- url     : https://prove2.me/theorems/f86388ea-8f0c-54ae-8ed7-d417528807f5
-- title:
--   Fr: span Tan
-- statement:
--   The Fr construction uses the span Tan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RedTanDefs.lean#L114-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RedTanDefs.lean#L114-L115

import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
import Definitions.hex_da.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FGe
import Definitions.hex_40.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedTanDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws
open UpperTheory.V.Ws.Fr
variable {O Γ : Type} [CommRing O] [Group Γ] (Φ : Fr O Γ) {R : Type} [CommRing R]
variable [TopologicalSpace Γ]

theorem UpperTheory.V.Ws.Fr.span_Tan (S : Finset (ℤ × ℤ)) (c : PD Φ.ι Γ R) : Submodule.span R (Φ.Tan S c) = Φ.TanS S c := by sorry
