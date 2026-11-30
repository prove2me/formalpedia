-- Prove2me | Theorems.hex_de.hex_af.Thm_P2M_UpperTheory_V_Pa_Til_map___259b07877a85
-- name    : P2M_UpperTheory_V_Pa_Til_map___259b07877a85
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:55:27.371426+00:00
-- url     : https://prove2.me/theorems/deafab68-614c-46d5-b000-d2b8e6e96788
-- title:
--   P2 M Upper Theory V Pa Til map   259b07877a85: P2 M Upper Theory V Pa Til map   259b07877a85
-- statement:
--   The P2 M Upper Theory V Pa Til map   259b07877a85 construction uses the P2 M Upper Theory V Pa Til map   259b07877a85 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/AlgebraMapEq.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/AlgebraMapEq.lean#L44-L47

import Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchedSupportCompletions
import Definitions.hex_14.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_AlgebraMapEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Pa
open UpperTheory.V.Pa.Til
variable (O O' R : Type) [CommRing O] [CommRing O'] [Algebra O O'] [CommRing R] [Algebra O R]
variable {O R} {R' : Type} [CommRing R'] [Algebra O R']

theorem P2M_UpperTheory_V_Pa_Til_map___259b07877a85 (f : R →ₐ[O] R') (a : R) : map O' f (ι O O' R a) = ι O O' R' (f a) := by sorry

alias «UpperTheory».«V».«Pa».«Til».«map_ι» := P2M_UpperTheory_V_Pa_Til_map___259b07877a85
