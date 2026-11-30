-- Prove2me | Theorems.hex_f2.hex_17.Thm_P2M_Formalism_BasicNotions_Examples__Ur_res_algClosed_76a7e1e51684
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_res_algClosed_76a7e1e51684
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:23:14.071419+00:00
-- url     : https://prove2.me/theorems/f21723aa-b22d-4be9-b102-bcf347a65d22
-- title:
--   P2 M Formalism Basic Notions Examples  Ur res alg Closed 76a7e1e51684: P2 M Formalism Basic Notions Examples  Ur res alg Closed 76a7e1e51684
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur res alg Closed 76a7e1e51684 construction uses the P2 M Formalism Basic Notions Examples  Ur res alg Closed 76a7e1e51684 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L182-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L182-L249

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)
variable {M} {π : C} (hπ : π ∈ M) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (hD : Disc M π)

theorem P2M_Formalism_BasicNotions_Examples__Ur_res_algClosed_76a7e1e51684 [IsAlgClosed C] (hM : Maximal (fun M => Disc M π) M) :
    IsAlgClosed (ResidueField (ball M)) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«res_algClosed» := P2M_Formalism_BasicNotions_Examples__Ur_res_algClosed_76a7e1e51684
