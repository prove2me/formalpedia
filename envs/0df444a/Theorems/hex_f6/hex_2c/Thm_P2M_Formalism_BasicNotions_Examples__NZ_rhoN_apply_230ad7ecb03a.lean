-- Prove2me | Theorems.hex_f6.hex_2c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_rhoN_apply_230ad7ecb03a
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_rhoN_apply_230ad7ecb03a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:08.249473+00:00
-- url     : https://prove2.me/theorems/f62cfefc-74ed-5ae8-a974-02a2499fd363
-- title:
--   P2 M Formalism Basic Notions Examples  NZ rho N apply 230ad7ecb03a: P2 M Formalism Basic Notions Examples  NZ rho N apply 230ad7ecb03a
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ rho N apply 230ad7ecb03a construction uses the P2 M Formalism Basic Notions Examples  NZ rho N apply 230ad7ecb03a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColC.lean#L109-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColC.lean#L109-L109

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_rhoN_apply_230ad7ecb03a (ι : Type) (a : (ZMod T)ˣ) (φ : FK ι) : rhoN T ι a φ = ((chiU T a : ℂˣ) : ℂ) • φ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«rhoN_apply» := P2M_Formalism_BasicNotions_Examples__NZ_rhoN_apply_230ad7ecb03a
