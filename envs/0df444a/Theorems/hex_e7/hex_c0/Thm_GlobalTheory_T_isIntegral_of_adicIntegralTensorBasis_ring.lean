-- Prove2me | Theorems.hex_e7.hex_c0.Thm_GlobalTheory_T_isIntegral_of_adicIntegralTensorBasis_ring
-- name    : GlobalTheory.T.isIntegral_of_adicIntegralTensorBasis_ring
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:56.950908+00:00
-- url     : https://prove2.me/theorems/e7c02708-ddde-5568-a9df-806ac07b0aca
-- title:
--   T: is Integral of adic Integral Tensor Basis ring
-- statement:
--   The T construction uses the is Integral of adic Integral Tensor Basis ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfAdicIntegralTensorBasisRingStatement.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfAdicIntegralTensorBasisRingStatement.lean#L11-L14

import Mathlib
import Definitions.hex_5b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfAdicIntegralTensorBasisRing
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_bb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfIsIntegralConj
import Definitions.hex_1e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscrMulMemOfIsIntegral
import Definitions.hex_5b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfAdicIntegralTensorBasisRingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isIntegral_of_adicIntegralTensorBasis_ring : ∀ (v : HeightOneSpectrum ℤ) (C : Type) [Ring C] [Algebra ℚ C] [FiniteDimensional ℚ C] (κ : Type)
    (b : Module.Basis κ ℚ C), IsIntB v b 1 → (∀ y z, IsIntB v b y → IsIntB v b z → IsIntB v b (y * z)) →
      ∀ y, IsIntB v b y → IsIntegral (v.adicCompletionIntegers ℚ) y := by sorry
