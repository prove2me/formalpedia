-- Prove2me | Theorems.hex_f5.hex_64.Thm_P2M_UpperTheory_V_Ws_Asm_res_map__93fd29d85fc3
-- name    : P2M_UpperTheory_V_Ws_Asm_res_map__93fd29d85fc3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:39:47.786789+00:00
-- url     : https://prove2.me/theorems/f5644d66-1d65-49a4-93e7-87c07e726b14
-- title:
--   P2 M Upper Theory V Ws Asm res map  93fd29d85fc3: P2 M Upper Theory V Ws Asm res map  93fd29d85fc3
-- statement:
--   The P2 M Upper Theory V Ws Asm res map  93fd29d85fc3 construction uses the P2 M Upper Theory V Ws Asm res map  93fd29d85fc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/SomeInOfLocZero.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/SomeInOfLocZero.lean#L11-L16

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_1c.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_AlgHomResUnique
import Definitions.hex_b4.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SomeInOfLocZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Asm
variable {O Γ R R' : Type} [CommRing O] [Group Γ] [CommRing R] [CommRing R'] {Φ : Fr O Γ} {a : O →+* R} {P : PD Φ.ι Γ R}

theorem P2M_UpperTheory_V_Ws_Asm_res_map__93fd29d85fc3 (h : Φ.Res a P) (f : R →+* R') : Φ.Res (f.comp a) (P.map f) := by sorry

alias «UpperTheory».«V».«Ws».«Asm».«res_map'» := P2M_UpperTheory_V_Ws_Asm_res_map__93fd29d85fc3
