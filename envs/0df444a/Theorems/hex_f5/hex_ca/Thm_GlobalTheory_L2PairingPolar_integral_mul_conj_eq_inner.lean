-- Prove2me | Theorems.hex_f5.hex_ca.Thm_GlobalTheory_L2PairingPolar_integral_mul_conj_eq_inner
-- name    : GlobalTheory.L2PairingPolar.integral_mul_conj_eq_inner
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:06:22.219465+00:00
-- url     : https://prove2.me/theorems/f5ca3d18-2e6b-55b2-a019-a52461b0dcfe
-- title:
--   L2 Pairing Polar: integral mul conj eq inner
-- statement:
--   The L2 Pairing Polar construction uses the integral mul conj eq inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryPreservesInnerProduct.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryPreservesInnerProduct.lean#L13-L20

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_fd.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPreservesInnerProduct
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.L2PairingPolar

theorem GlobalTheory.L2PairingPolar.integral_mul_conj_eq_inner {X : Type} [MeasurableSpace X] {μ : Measure X} {u v : X → ℂ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ∫ x, u x * starRingEnd ℂ (v x) ∂μ = inner ℂ hv.toLp hu.toLp := by sorry
