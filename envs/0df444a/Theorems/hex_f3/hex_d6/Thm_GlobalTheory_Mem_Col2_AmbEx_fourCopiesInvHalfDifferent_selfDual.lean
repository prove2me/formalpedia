-- Prove2me | Theorems.hex_f3.hex_d6.Thm_GlobalTheory_Mem_Col2_AmbEx_fourCopiesInvHalfDifferent_selfDual
-- name    : GlobalTheory.Mem.Col2.AmbEx.fourCopiesInvHalfDifferent_selfDual
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:45:12.880969+00:00
-- url     : https://prove2.me/theorems/f3d664bc-e5cd-5ecf-a396-728e729bd96c
-- title:
--   Amb Ex: four Copies Inv Half Different self Dual
-- statement:
--   The Amb Ex construction uses the four Copies Inv Half Different self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntMulMemInvHalfDifferent.lean#L133-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntMulMemInvHalfDifferent.lean#L133-L148

import Mathlib
import Definitions.hex_79.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralHalf
import Definitions.hex_a6.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyIsoKGStatement
import Definitions.hex_eb.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexLinearExtensionOfTraceIsometryStatement
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMemStatement
import Definitions.hex_b3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryMulIntegralAtSplitPrimeStatement
import Definitions.hex_6b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfDualLatticeStandardAtRationalPrimeStatement
import Definitions.hex_0f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeOverSplitNotMemConjStatement
import Definitions.hex_77.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComapSingleSpanAlgebraMapNumberFieldStatement
import Definitions.hex_db.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteExtensionCapitulationComplexStatement
import Definitions.hex_c5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCurveLatticeStatement
import Definitions.hex_aa.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMulMemInvHalfDifferent
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Matrix
open scoped BigOperators
open GlobalTheory.Mem.Col2.AmbEx
variable {R : Ranks} (H : Host R)

theorem GlobalTheory.Mem.Col2.AmbEx.fourCopiesInvHalfDifferent_selfDual (x : Fin 4 → H.E) : x ∈ lat4 H ↔ ∀ y ∈ lat4 H,
    ∑ a, Algebra.trace H.K H.E (x a * H.conj (y a)) ∈ (algebraMap (𝓞 H.K) H.K).range := by sorry
