-- Prove2me | Theorems.hex_dc.hex_bf.Thm_GlobalTheory_EtC_FieldTw_cyclotomic_aeval_eq_zero
-- name    : GlobalTheory.EtC.FieldTw.cyclotomic_aeval_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:50:18.29479+00:00
-- url     : https://prove2.me/theorems/dcbfd936-5e88-55f7-a5a4-3ed4223cb13c
-- title:
--   Field Tw: cyclotomic aeval eq zero
-- statement:
--   The Field Tw construction uses the cyclotomic aeval eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyFieldEqGaloisCohomology.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyFieldEqGaloisCohomology.lean#L53-L56

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_6f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyFieldAddEquivGaloisStatement
import Definitions.hex_ce.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeRankOneEtaleSheafEquivLocallyConstantStatement
import Definitions.hex_4d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantSpecLocalRingConstBijectiveStatement
import Definitions.hex_08.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistFinitaryStatement
import Definitions.hex_04.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistIsFreeRankOneOnGeneratorSectionStatement
import Definitions.hex_30.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyFieldEqGaloisCohomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FieldTw

theorem GlobalTheory.EtC.FieldTw.cyclotomic_aeval_eq_zero {Ω : Type} [Field Ω] {q : ℕ} [NeZero q] {ζ : Ω} (hζ : IsPrimitiveRoot ζ q) :
    Polynomial.aeval ζ (Polynomial.cyclotomic q ℤ) = 0 := by sorry
