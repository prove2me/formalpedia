-- Prove2me | Theorems.hex_f0.hex_14.Thm_P2M_Formalism_BasicNotions_Examples__exists_lamExt_58dcdd629070
-- name    : P2M_Formalism_BasicNotions_Examples__exists_lamExt_58dcdd629070
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:08:41.479025+00:00
-- url     : https://prove2.me/theorems/f0146955-557d-50dc-bf79-369a8e13c78a
-- title:
--   P2 M Formalism Basic Notions Examples  exists lam Ext 58dcdd629070: P2 M Formalism Basic Notions Examples  exists lam Ext 58dcdd629070
-- statement:
--   The P2 M Formalism Basic Notions Examples  exists lam Ext 58dcdd629070 construction uses the P2 M Formalism Basic Notions Examples  exists lam Ext 58dcdd629070 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExistsHomOfBasis.lean#L61-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExistsHomOfBasis.lean#L61-L72

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_3e.hex_6e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocG
import Definitions.hex_cd.hex_80.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsHomOfBasis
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
open NumberField IsDedekindDomain

theorem P2M_Formalism_BasicNotions_Examples__exists_lamExt_58dcdd629070 {K : Type} [Field K] [NumberField K] (e : K →+* ℂ) {C : Type} [Field C] [IsAlgClosed C]
    (f : K →+* C) : ∃ lam : (algebraicClosure ℚ ℂ) →+* C, ∀ x : K, ∃ hx : e x ∈ algebraicClosure ℚ ℂ,
      f x = lam ⟨e x, hx⟩ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«exists_lamExt» := P2M_Formalism_BasicNotions_Examples__exists_lamExt_58dcdd629070
