-- Prove2me | Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
-- name    : P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:02:35.419362+00:00
-- url     : https://prove2.me/theorems/fe52b207-466a-54f4-8b82-b6ca8d4462c4
-- title:
--   P2 M Upper Theory V abelian  ev C 7eb6eca78d51: P2 M Upper Theory V abelian  ev C 7eb6eca78d51
-- statement:
--   The P2 M Upper Theory V abelian  ev C 7eb6eca78d51 construction uses the P2 M Upper Theory V abelian  ev C 7eb6eca78d51 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/IsCharOneOfSubsingleton.lean#L141-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/IsCharOneOfSubsingleton.lean#L141-L142

import Mathlib
import Definitions.hex_3f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.abelian₂
variable {O : Type*} [CommRing O] [IsLocalRing O]

theorem P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51 [IsAdicComplete (maximalIdeal O) O] (a : maximalIdeal O) (r : O) : ev a (C r) = r := by sorry

alias «UpperTheory».«V».«abelian₂».«ev_C» := P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
