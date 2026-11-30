-- Prove2me | Theorems.hex_fd.hex_06.Thm_GlobalTheory_Mem_RayNo_mem_principalRay_of_eq
-- name    : GlobalTheory.Mem.RayNo.mem_principalRay_of_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:50:29.595796+00:00
-- url     : https://prove2.me/theorems/fd064b2e-569e-523e-931b-2834006dcec7
-- title:
--   Ray No: mem principal Ray of eq
-- statement:
--   The Ray No construction uses the mem principal Ray of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RayClassNumberBounds.lean#L136-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RayClassNumberBounds.lean#L136-L143

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b5.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormOneSevenOneTwo
import Definitions.hex_eb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegralOfMemRayI
import Definitions.hex_23.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassNumberBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RayNo
open GlobalTheory.Mem.An GlobalTheory.Mem.RayData
variable {K : Type} [Field K] [NumberField K] {𝔮 : Ideal (𝓞 K)}

theorem GlobalTheory.Mem.RayNo.mem_principalRay_of_eq {I J : Ideal (𝓞 K)} (hI0 : I ≠ ⊥) (hJ0 : J ≠ ⊥) {a b : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha1 : a - 1 ∈ 𝔮) (hb1 : b - 1 ∈ 𝔮) (h : Ideal.span {a} * I = Ideal.span {b} * J) :
    (idealUnit I hI0)⁻¹ * idealUnit J hJ0 ∈ rayP 𝔮 := by sorry
