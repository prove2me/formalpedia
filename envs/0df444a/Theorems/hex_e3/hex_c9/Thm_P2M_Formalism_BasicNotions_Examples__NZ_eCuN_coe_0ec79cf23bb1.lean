-- Prove2me | Theorems.hex_e3.hex_c9.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eCuN_coe_0ec79cf23bb1
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_eCuN_coe_0ec79cf23bb1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:26:18.558732+00:00
-- url     : https://prove2.me/theorems/e3c92985-97cd-5583-bfd7-5646129381a0
-- title:
--   P2 M Formalism Basic Notions Examples  NZ e Cu N coe 0ec79cf23bb1: P2 M Formalism Basic Notions Examples  NZ e Cu N coe 0ec79cf23bb1
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ e Cu N coe 0ec79cf23bb1 construction uses the P2 M Formalism Basic Notions Examples  NZ e Cu N coe 0ec79cf23bb1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColH.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColH.lean#L70-L72

import Definitions.hex_5c.hex_c4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColC
import Definitions.hex_64.hex_bb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColH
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
variable {R : Ranks} {Tau : Type} [Fintype Tau] (hc : Tau → HCParam R) (K : ClsPkg) (T : ℕ) [hT : Fact T.Prime]
  (Dst : ℝ) (hD : 0 < Dst) (du : ℕ) (hdu : 0 < du) (Gam : ℝ) (hG : 1 < Gam)

theorem P2M_Formalism_BasicNotions_Examples__NZ_eCuN_coe_0ec79cf23bb1 (φ : MuN (K.cls 0)) :
    ((eCuN hc K T Dst hD du hdu Gam hG φ : (atTN hc K T Dst hD du hdu Gam hG).Mu0) : FK (K.cls 0)) =
      eE (K.cls 0) φ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«eCuN_coe» := P2M_Formalism_BasicNotions_Examples__NZ_eCuN_coe_0ec79cf23bb1
