-- Prove2me | Theorems.hex_e4.hex_b4.Thm_GlobalTheory_ScalRight_extTensor_detRep_eq
-- name    : GlobalTheory.ScalRight.extTensor_detRep_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:36:35.521141+00:00
-- url     : https://prove2.me/theorems/e4b4e9d8-594e-5cce-b720-55373f90a8ae
-- title:
--   Scal Right: ext Tensor det Rep eq
-- statement:
--   The Scal Right construction uses the ext Tensor det Rep eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialRight.lean#L65-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialRight.lean#L65-L73

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_6b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.ScalRight

theorem GlobalTheory.ScalRight.extTensor_detRep_eq {k : Type} [Field k] {u v : ℕ} (χ₁ χ₂ : kˣ →* ℂˣ)
    (h : GL (Fin u) k × GL (Fin v) k) :
    extTensor (detRep (Fin u) χ₁) (detRep (Fin v) χ₂) h =
      ((χ₁ (GeneralLinearGroup.det h.1) : ℂ) * (χ₂ (GeneralLinearGroup.det h.2) : ℂ)) • LinearMap.id := by sorry
