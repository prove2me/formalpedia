-- Prove2me | Theorems.hex_fb.hex_90.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_plEq_plLEquiv_42c2d56309a9
-- name    : P2M_Formalism_BasicNotions_Examples__PlOver_plEq_plLEquiv_42c2d56309a9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:58:21.042054+00:00
-- url     : https://prove2.me/theorems/fb9057f0-0455-5599-886e-9466f7992618
-- title:
--   P2 M Formalism Basic Notions Examples  Pl Over pl Eq pl LEquiv 42c2d56309a9: P2 M Formalism Basic Notions Examples  Pl Over pl Eq pl LEquiv 42c2d56309a9
-- statement:
--   The P2 M Formalism Basic Notions Examples  Pl Over pl Eq pl LEquiv 42c2d56309a9 construction uses the P2 M Formalism Basic Notions Examples  Pl Over pl Eq pl LEquiv 42c2d56309a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlLBridge.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlLBridge.lean#L16-L18

import Definitions.hex_4b.hex_58.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlOver
import Definitions.hex_d8.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlLBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.PlOver
open NumberField IsDedekindDomain
variable (D : D7)

theorem P2M_Formalism_BasicNotions_Examples__PlOver_plEq_plLEquiv_42c2d56309a9 (p : ℕ) [Fact p.Prime]
    (v : {v : HeightOneSpectrum (𝓞 D.what₂.LL) // ((p : ℕ) : 𝓞 D.what₂.LL) ∈ v.asIdeal}) :
    D.plEq (plLEquiv D p v).1 = v.1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«PlOver».«plEq_plLEquiv» := P2M_Formalism_BasicNotions_Examples__PlOver_plEq_plLEquiv_42c2d56309a9
