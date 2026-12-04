-- Prove2me | Theorems.hex_f2.hex_47.Thm_P2M_Formalism_BasicNotions_Examples__NZ_starProj_congr_693d67595866
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_starProj_congr_693d67595866
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:07:45.237737+00:00
-- url     : https://prove2.me/theorems/f24740fb-d662-5cda-8041-3973535cace2
-- title:
--   P2 M Formalism Basic Notions Examples  NZ star Proj congr 693d67595866: P2 M Formalism Basic Notions Examples  NZ star Proj congr 693d67595866
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ star Proj congr 693d67595866 construction uses the P2 M Formalism Basic Notions Examples  NZ star Proj congr 693d67595866 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowF.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowF.lean#L79-L82

import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_de.hex_f4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowE
import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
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

theorem P2M_Formalism_BasicNotions_Examples__NZ_starProj_congr_693d67595866 {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {A B : Submodule ℂ V}
    (h : A = B) (iA : A.HasOrthogonalProjection) (iB : B.HasOrthogonalProjection) (x : V) :
    A.starProjection x = B.starProjection x := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«starProj_congr» := P2M_Formalism_BasicNotions_Examples__NZ_starProj_congr_693d67595866
