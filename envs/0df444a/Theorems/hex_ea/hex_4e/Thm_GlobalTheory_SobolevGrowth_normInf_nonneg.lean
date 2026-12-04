-- Prove2me | Theorems.hex_ea.hex_4e.Thm_GlobalTheory_SobolevGrowth_normInf_nonneg
-- name    : GlobalTheory.SobolevGrowth.normInf_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:35:35.22452+00:00
-- url     : https://prove2.me/theorems/ea4e917a-3b7d-535a-a5d1-4d0470b8d4c3
-- title:
--   Sobolev Growth: norm Inf nonneg
-- statement:
--   The Sobolev Growth construction uses the norm Inf nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SobolevBoundForSmoothVectors.lean#L148-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SobolevBoundForSmoothVectors.lean#L148-L150

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_93.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedAutomorphicHasRepresentativeStatement
import Definitions.hex_65.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSobolevInequalityAdelicUnitaryStatement
import Definitions.hex_2e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NcardRationalPointsTranslatedCompactLePowStatement
import Definitions.hex_d3.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorAutomorphicDerivativesStatement
import Definitions.hex_de.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevBoundForSmoothVectors
import Theorems.hex_da.hex_18.Thm_GlobalTheory_Mem_AutSpace_normInf_nonneg
import Theorems.hex_14.hex_72.Thm_GlobalTheory_RatCount_normInf_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SobolevGrowth
variable {D : D7}

theorem GlobalTheory.SobolevGrowth.normInf_nonneg (θ : InfFam D) (V : HSp D) (g : GA D V) : 0 ≤ normInf θ V g := by sorry
