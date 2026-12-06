-- Prove2me | Theorems.hex_fc.hex_f9.Thm_GlobalTheory_MulVecTensorResolution_mulVec_map_resolution
-- name    : GlobalTheory.MulVecTensorResolution.mulVec_map_resolution
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:03:52.842712+00:00
-- url     : https://prove2.me/theorems/fcf9e2f0-934e-51bd-baa3-d86c62668cd6
-- title:
--   Mul Vec Tensor Resolution: mul Vec map resolution
-- statement:
--   The Mul Vec Tensor Resolution construction uses the mul Vec map resolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecMapResolution.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecMapResolution.lean#L40-L47

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_72.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ArchimedeanMajorantStabilisersConjugate
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPolynomialFockThetaVectorWeilOperatorCartan
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LowerLiftsZeroOfWittIdxEqZero
import Definitions.hex_57.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecMapResolution
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.MulVecTensorResolution
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.MulVecTensorResolution.mulVec_map_resolution {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {n m t : ℕ}
    {e e' : Matrix (Fin n) (Fin t) R} {i₀ : Matrix (Fin n) (Fin m) R} {qX qY : Matrix (Fin t) (Fin n) R}
    {q0 : Matrix (Fin m) (Fin n) R} (h : e * qX + i₀ * q0 + e' * qY = 1) (y : Fin n → S) :
    y = e.map φ *ᵥ (qX.map φ *ᵥ y) + i₀.map φ *ᵥ (q0.map φ *ᵥ y) + e'.map φ *ᵥ (qY.map φ *ᵥ y) := by sorry
