-- Prove2me | Theorems.hex_f2.hex_35.Thm_P2M_GlobalTheory_EtC_PrCx_push_d__48f6abe6e79a
-- name    : P2M_GlobalTheory_EtC_PrCx_push_d__48f6abe6e79a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:59:11.759259+00:00
-- url     : https://prove2.me/theorems/f235aef5-112f-5d29-b50a-c0bc8a841a3c
-- title:
--   P2 M Global Theory Et C Pr Cx push d  48f6abe6e79a: P2 M Global Theory Et C Pr Cx push d  48f6abe6e79a
-- statement:
--   The P2 M Global Theory Et C Pr Cx push d  48f6abe6e79a construction uses the P2 M Global Theory Et C Pr Cx push d  48f6abe6e79a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismChainComplexBoundaryIdentities.lean#L169-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismChainComplexBoundaryIdentities.lean#L169-L174

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlternatingSumZero
import Definitions.hex_2b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrismChainComplexBoundaryIdentities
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PrCx
open SimplexCategory Finsupp

theorem P2M_GlobalTheory_EtC_PrCx_push_d__48f6abe6e79a {N M : ℕ} (θ : SimplexCategory.mk N ⟶ SimplexCategory.mk M) (z : Pr N) :
    Pr.push θ z.d₂ = Pr.d₂ (⟨z.1, z.2.1, z.2.2.1 ≫ θ, z.2.2.2 ≫ θ⟩ : Pr M) := by sorry

alias «GlobalTheory».«EtC».«PrCx».«push_d₂» := P2M_GlobalTheory_EtC_PrCx_push_d__48f6abe6e79a
