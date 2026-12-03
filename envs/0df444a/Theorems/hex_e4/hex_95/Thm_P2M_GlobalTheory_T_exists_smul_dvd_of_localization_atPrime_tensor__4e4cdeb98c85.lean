-- Prove2me | Theorems.hex_e4.hex_95.Thm_P2M_GlobalTheory_T_exists_smul_dvd_of_localization_atPrime_tensor__4e4cdeb98c85
-- name    : P2M_GlobalTheory_T_exists_smul_dvd_of_localization_atPrime_tensor__4e4cdeb98c85
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T23:58:55.828173+00:00
-- url     : https://prove2.me/theorems/e4952832-706f-55db-aa33-62c325cfcb2b
-- title:
--   P2 M Global Theory T exists smul dvd of localization at Prime tensor  4e4cdeb98c85: P2 M Global Theory T exists smul dvd of localization at Prime tensor  4e4cdeb98c85
-- statement:
--   The P2 M Global Theory T exists smul dvd of localization at Prime tensor  4e4cdeb98c85 construction uses the P2 M Global Theory T exists smul dvd of localization at Prime tensor  4e4cdeb98c85 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulDvdOfLocalizationAtPrimeTensorStatement.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulDvdOfLocalizationAtPrimeTensorStatement.lean#L8-L13

import Mathlib
import Definitions.hex_94.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulDvdOfLocalizationAtPrimeTensor
import Mathlib
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_ca.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMapGalElt
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulDvdOfLocalizationAtPrimeTensorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_smul_dvd_of_localization_atPrime_tensor__4e4cdeb98c85 : ∀ (R C O : Type) [CommRing R] [CommRing C] [Algebra R C] [CommRing O] [Algebra R O]
    (Q : Ideal O) [Q.IsPrime] (b : R) (m : O ⊗[R] C),
    (∃ m' : Localization.AtPrime Q ⊗[R] C,
      (IsScalarTower.toAlgHom R O (Localization.AtPrime Q)).toLinearMap.rTensor C m = algebraMap R (Localization.AtPrime Q) b • m') →
    ∃ s ∉ Q, ∃ m' : O ⊗[R] C, s • m = algebraMap R O b • m' := by sorry

alias «GlobalTheory».«T».«exists_smul_dvd_of_localization_atPrime_tensor'» := P2M_GlobalTheory_T_exists_smul_dvd_of_localization_atPrime_tensor__4e4cdeb98c85
