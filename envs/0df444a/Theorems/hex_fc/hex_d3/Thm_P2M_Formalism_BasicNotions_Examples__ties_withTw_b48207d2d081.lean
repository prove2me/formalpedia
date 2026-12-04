-- Prove2me | Theorems.hex_fc.hex_d3.Thm_P2M_Formalism_BasicNotions_Examples__ties_withTw_b48207d2d081
-- name    : P2M_Formalism_BasicNotions_Examples__ties_withTw_b48207d2d081
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:22:28.464234+00:00
-- url     : https://prove2.me/theorems/fcd3978f-83f9-5d11-ab8e-dc8763477621
-- title:
--   P2 M Formalism Basic Notions Examples  ties with Tw b48207d2d081: P2 M Formalism Basic Notions Examples  ties with Tw b48207d2d081
-- statement:
--   The P2 M Formalism Basic Notions Examples  ties with Tw b48207d2d081 construction uses the P2 M Formalism Basic Notions Examples  ties with Tw b48207d2d081 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NStageTrivialCharacterCoeffEq.lean#L43-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NStageTrivialCharacterCoeffEq.lean#L43-L58

import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_88.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_SignSplitEquivInl
import Definitions.hex_9c.hex_2d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NStageTrivialCharacterCoeffEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain Formalism.MainNotions.S

theorem P2M_Formalism_BasicNotions_Examples__ties_withTw_b48207d2d081 (D : D7) (W : TwGap D) (hcd : D.s.cdScale = CD.cdScaleOf D.cd) (hds : dsigTie D)
    (hper : ∀ u μ φ F, D.what₂.perCol u μ φ F = 0) (hB : ∀ u φ F, D.what₂.Bu u φ F = 0)
    (hFT : IsEmpty D.what₂.FT)
    (hgal : IsGalois ℚ ↥D.LL0 := by exact Formalism.BasicNotions.Examples₂.galTop _ rfl) :
    Ties (withTw D W) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«ties_withTw» := P2M_Formalism_BasicNotions_Examples__ties_withTw_b48207d2d081
