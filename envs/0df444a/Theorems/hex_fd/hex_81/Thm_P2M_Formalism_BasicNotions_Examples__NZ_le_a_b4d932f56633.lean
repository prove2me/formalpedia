-- Prove2me | Theorems.hex_fd.hex_81.Thm_P2M_Formalism_BasicNotions_Examples__NZ_le_a_b4d932f56633
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_le_a_b4d932f56633
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:32:14.411479+00:00
-- url     : https://prove2.me/theorems/fd81a3d6-a58f-5d17-8d4f-ed26080457a4
-- title:
--   P2 M Formalism Basic Notions Examples  NZ le a b4d932f56633: P2 M Formalism Basic Notions Examples  NZ le a b4d932f56633
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ le a b4d932f56633 construction uses the P2 M Formalism Basic Notions Examples  NZ le a b4d932f56633 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L90-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L90-L90

import Definitions.hex_fb.hex_54.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowP
import Definitions.hex_ec.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable {n : ℕ} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  (b : OrthonormalBasis (Fin n) ℂ EE) (a n1 : ℕ) (hn : n ≤ n1) (h1 : n1 ≤ a)
include hn h1

theorem P2M_Formalism_BasicNotions_Examples__NZ_le_a_b4d932f56633 : n ≤ a := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«le_a» := P2M_Formalism_BasicNotions_Examples__NZ_le_a_b4d932f56633
