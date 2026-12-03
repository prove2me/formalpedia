-- Prove2me | Theorems.hex_e8.hex_e7.Thm_GlobalTheory_EtC_LaurentFinite_laurentProd_C_mul_T
-- name    : GlobalTheory.EtC.LaurentFinite.laurentProd_C_mul_T
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:22:05.714504+00:00
-- url     : https://prove2.me/theorems/e8e73129-d1cd-506d-bedb-dffed01935a3
-- title:
--   Laurent Finite: laurent Prod C mul T
-- statement:
--   The Laurent Finite construction uses the laurent Prod C mul T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyLaurentVanishingFiniteAlgebra.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyLaurentVanishingFiniteAlgebra.lean#L50-L54

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijective
import Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraStrictlyHenselianInductionStatement
import Definitions.hex_55.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyLaurentVanishingFiniteAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LaurentFinite

theorem GlobalTheory.EtC.LaurentFinite.laurentProd_C_mul_T (T₁ T₂ : Type) [CommRing T₁] [CommRing T₂] (c : T₁ × T₂) (n : ℤ) :
    laurentProd T₁ T₂ (LaurentPolynomial.C c * LaurentPolynomial.T n) =
      (LaurentPolynomial.C c.1 * LaurentPolynomial.T n, LaurentPolynomial.C c.2 * LaurentPolynomial.T n) := by sorry
