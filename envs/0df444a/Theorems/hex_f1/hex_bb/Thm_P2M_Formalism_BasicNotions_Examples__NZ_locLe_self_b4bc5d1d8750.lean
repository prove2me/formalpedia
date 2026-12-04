-- Prove2me | Theorems.hex_f1.hex_bb.Thm_P2M_Formalism_BasicNotions_Examples__NZ_locLe_self_b4bc5d1d8750
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_locLe_self_b4bc5d1d8750
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:53:57.139479+00:00
-- url     : https://prove2.me/theorems/f1bbe412-fdf4-5de7-a4c7-a0f69e65220b
-- title:
--   P2 M Formalism Basic Notions Examples  NZ loc Le self b4bc5d1d8750: P2 M Formalism Basic Notions Examples  NZ loc Le self b4bc5d1d8750
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ loc Le self b4bc5d1d8750 construction uses the P2 M Formalism Basic Notions Examples  NZ loc Le self b4bc5d1d8750 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowX.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowX.lean#L37-L39

import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bd.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColG
import Definitions.hex_48.hex_a6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowX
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
variable (D : D7)

theorem P2M_Formalism_BasicNotions_Examples__NZ_locLe_self_b4bc5d1d8750 (w : HeightOneSpectrum (𝓞 D.what₂.LL)) {V : Type} [AddCommGroup V] [Module (𝓞 D.what₂.LL) V]
    (A : Submodule (𝓞 D.what₂.LL) V) : DV.LocLe w 0 A A := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«locLe_self» := P2M_Formalism_BasicNotions_Examples__NZ_locLe_self_b4bc5d1d8750
