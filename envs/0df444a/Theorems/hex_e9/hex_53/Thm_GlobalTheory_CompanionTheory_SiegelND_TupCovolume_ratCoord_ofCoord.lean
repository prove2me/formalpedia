-- Prove2me | Theorems.hex_e9.hex_53.Thm_GlobalTheory_CompanionTheory_SiegelND_TupCovolume_ratCoord_ofCoord
-- name    : GlobalTheory.CompanionTheory.SiegelND.TupCovolume.ratCoord_ofCoord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:22:06.741708+00:00
-- url     : https://prove2.me/theorems/e95350f4-8b20-5853-950e-248889ac7fe1
-- title:
--   Tup Covolume: rat Coord of Coord
-- statement:
--   The Tup Covolume construction uses the rat Coord of Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TupleSpaceCovolumeFormula.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TupleSpaceCovolumeFormula.lean#L22-L26

import Mathlib
import Definitions.hex_38.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicMeasureEulerProductDecomposition
import Definitions.hex_06.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_MeasProps
import Definitions.hex_68.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TupleSpaceCovolumeFormula
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.TupCovolume
open MeasureTheory HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SiegelND.DxN PositivityTheory.SiegelWeilFormula.KWhit.MeasP
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.SiegelND.TupCovolume.ratCoord_ofCoord {d M n : ℕ} (b : Module.Basis (Fin d) F E) (c : Fin n × (Fin M × Fin d) → F) :
    ratCoord b (ofCoord b c) = c := by sorry
