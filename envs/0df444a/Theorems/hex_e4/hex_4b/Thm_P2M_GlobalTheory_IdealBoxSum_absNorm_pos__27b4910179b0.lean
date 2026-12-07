-- Prove2me | Theorems.hex_e4.hex_4b.Thm_P2M_GlobalTheory_IdealBoxSum_absNorm_pos__27b4910179b0
-- name    : P2M_GlobalTheory_IdealBoxSum_absNorm_pos__27b4910179b0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:48:19.36816+00:00
-- url     : https://prove2.me/theorems/e44b3ec9-1a19-5822-af79-530ea167b353
-- title:
--   P2 M Global Theory Ideal Box Sum abs Norm pos  27b4910179b0: P2 M Global Theory Ideal Box Sum abs Norm pos  27b4910179b0
-- statement:
--   The P2 M Global Theory Ideal Box Sum abs Norm pos  27b4910179b0 construction uses the P2 M Global Theory Ideal Box Sum abs Norm pos  27b4910179b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormWeightedCountBound.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormWeightedCountBound.lean#L26-L31

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_e3.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealIntersectionNormSeriesBoundStatement
import Definitions.hex_d7.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubidealNormPowerSeriesBoundStatement
import Definitions.hex_7c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedNormIdealElementsFiniteCountStatement
import Definitions.hex_70.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePointWeightedPowerSumBoundStatement
import Definitions.hex_de.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormWeightedCountBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IdealBoxSum
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_IdealBoxSum_absNorm_pos__27b4910179b0 {K : Type} [Field K] [NumberField K]
    {I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K} (hI : I ≠ 0) :
    (0 : ℝ) < (FractionalIdeal.absNorm I : ℝ) := by sorry

alias «GlobalTheory».«IdealBoxSum».«absNorm_pos'» := P2M_GlobalTheory_IdealBoxSum_absNorm_pos__27b4910179b0
