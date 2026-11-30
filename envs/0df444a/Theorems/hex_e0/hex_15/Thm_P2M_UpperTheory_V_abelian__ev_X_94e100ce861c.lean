-- Prove2me | Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
-- name    : P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:02:50.581551+00:00
-- url     : https://prove2.me/theorems/e01506c7-cb51-4683-b398-b8eb020e90b4
-- title:
--   P2 M Upper Theory V abelian  ev X 94e100ce861c: P2 M Upper Theory V abelian  ev X 94e100ce861c
-- statement:
--   The P2 M Upper Theory V abelian  ev X 94e100ce861c construction uses the P2 M Upper Theory V abelian  ev X 94e100ce861c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/IsCharOneOfSubsingleton.lean#L138-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/IsCharOneOfSubsingleton.lean#L138-L139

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

theorem P2M_UpperTheory_V_abelian__ev_X_94e100ce861c [IsAdicComplete (maximalIdeal O) O] (a : maximalIdeal O) : ev a X = a := by sorry

alias «UpperTheory».«V».«abelian₂».«ev_X» := P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
