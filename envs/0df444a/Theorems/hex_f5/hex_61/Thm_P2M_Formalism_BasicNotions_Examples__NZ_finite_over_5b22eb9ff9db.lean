-- Prove2me | Theorems.hex_f5.hex_61.Thm_P2M_Formalism_BasicNotions_Examples__NZ_finite_over_5b22eb9ff9db
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_finite_over_5b22eb9ff9db
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:33.103515+00:00
-- url     : https://prove2.me/theorems/f561cd80-2310-5aa2-aa2d-23fa642ad037
-- title:
--   P2 M Formalism Basic Notions Examples  NZ finite over 5b22eb9ff9db: P2 M Formalism Basic Notions Examples  NZ finite over 5b22eb9ff9db
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ finite over 5b22eb9ff9db construction uses the P2 M Formalism Basic Notions Examples  NZ finite over 5b22eb9ff9db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColD.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColD.lean#L44-L46

import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_5b.hex_50.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColB
import Definitions.hex_85.hex_cb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColD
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
open NumberField IsDedekindDomain Formalism.MainNotions.G Classical
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module (𝓞 K) V]

theorem P2M_Formalism_BasicNotions_Examples__NZ_finite_over_5b22eb9ff9db (t : 𝓞 K) (ht : t ≠ 0) : {v : HeightOneSpectrum (𝓞 K) | t ∈ v.asIdeal}.Finite := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«finite_over» := P2M_Formalism_BasicNotions_Examples__NZ_finite_over_5b22eb9ff9db
