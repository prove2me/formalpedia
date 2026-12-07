-- Prove2me | Theorems.hex_dc.hex_f0.Thm_UpperTheory_Reformulated_B_Grk2_pVecU_of
-- name    : UpperTheory.Reformulated.B.Grk2.pVecU_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:13:31.651649+00:00
-- url     : https://prove2.me/theorems/dcf0df63-cd4f-5ffb-be5f-5fe07d88bcc0
-- title:
--   Grk2: p Vec U of
-- statement:
--   The Grk2 construction uses the p Vec U of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LevEraseLe.lean#L54-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LevEraseLe.lean#L54-L112

import Mathlib
import Definitions.hex_28.hex_a4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CentralEig2
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_0d.hex_38.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsOpenStabilizerLinearMap
import Definitions.hex_58.hex_90.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsGoodWithoutBad
import Definitions.hex_2b.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LevEraseLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open UpperTheory.Gal.CertificateRingHomMap

theorem UpperTheory.Reformulated.B.Grk2.pVecU_of :
    UpperTheory.Gal.CertificateRingHomMap.NbhdU → UpperTheory.Gal.CertificateRingHomMap.StepAt → UpperTheory.Gal.CertificateRingHomMap.SphType → UpperTheory.Gal.CertificateRingHomMap.LocComm → UpperTheory.Gal.CertificateRingHomMap.VecU := by sorry
