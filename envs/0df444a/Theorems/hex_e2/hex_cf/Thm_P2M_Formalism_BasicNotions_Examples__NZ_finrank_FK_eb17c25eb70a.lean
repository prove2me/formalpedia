-- Prove2me | Theorems.hex_e2.hex_cf.Thm_P2M_Formalism_BasicNotions_Examples__NZ_finrank_FK_eb17c25eb70a
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_finrank_FK_eb17c25eb70a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:22:37.514643+00:00
-- url     : https://prove2.me/theorems/e2cfc306-cb30-52dc-87ac-573273145c21
-- title:
--   P2 M Formalism Basic Notions Examples  NZ finrank FK eb17c25eb70a: P2 M Formalism Basic Notions Examples  NZ finrank FK eb17c25eb70a
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ finrank FK eb17c25eb70a construction uses the P2 M Formalism Basic Notions Examples  NZ finrank FK eb17c25eb70a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColC.lean#L149-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColC.lean#L149-L150

import Definitions.hex_01.hex_de.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ClassRecordRowDimensionZero
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop
import Definitions.hex_5c.hex_c4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColC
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
variable {R : Ranks} {Tau : Type} [Fintype Tau] (hc : Tau → HCParam R) (K : ClsPkg)
variable (T : ℕ) [hT : Fact T.Prime]
variable (Dst : ℝ) (hD : 0 < Dst) (du : ℕ) (hdu : 0 < du) (Gam : ℝ) (hG : 1 < Gam)

theorem P2M_Formalism_BasicNotions_Examples__NZ_finrank_FK_eb17c25eb70a (ι : Type) [Fintype ι] : Module.finrank ℂ (FK ι) = Fintype.card ι := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«finrank_FK» := P2M_Formalism_BasicNotions_Examples__NZ_finrank_FK_eb17c25eb70a
