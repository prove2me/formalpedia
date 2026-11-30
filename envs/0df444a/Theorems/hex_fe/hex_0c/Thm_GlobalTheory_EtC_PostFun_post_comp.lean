-- Prove2me | Theorems.hex_fe.hex_0c.Thm_GlobalTheory_EtC_PostFun_post_comp
-- name    : GlobalTheory.EtC.PostFun.post_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:01:48.628547+00:00
-- url     : https://prove2.me/theorems/fe0c7b98-2f33-5a96-83d6-b144a63f4b95
-- title:
--   Post Fun: post comp
-- statement:
--   The Post Fun construction uses the post comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HypercohomologyCoefficientMapFunctorialAdditive.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HypercohomologyCoefficientMapFunctorialAdditive.lean#L51-L54

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_13.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHypercohomologyIsoOfInjectiveResolution
import Definitions.hex_29.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorial
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyCoefficientMapFunctorialAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PostFun
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.PostFun.post_comp (K : Cx R) {F G M : Shv R} (φ : F ⟶ G) (ψ : G ⟶ M) (n : ℤ) (x : HK R K F n) :
    HK.post R K (φ ≫ ψ) n x = HK.post R K ψ n (HK.post R K φ n x) := by sorry
