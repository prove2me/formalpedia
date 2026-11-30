-- Prove2me | Theorems.hex_ee.hex_a7.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_sz_gblocks
-- name    : Formalism.FourierDecayAlt.P.SliceLastLevel.sz_gblocks
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T20:08:15.384633+00:00
-- url     : https://prove2.me/theorems/eea79fc3-c5fb-445e-b91e-5c0386e44f89
-- title:
--   Slice Last Level: sz gblocks
-- statement:
--   The Slice Last Level construction uses the sz gblocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SliceLastLevel.lean#L280-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SliceLastLevel.lean#L280-L300

import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_25.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFactor
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_5b.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothnessOnGoodSet
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceLastLevel
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF Formalism.FourierDecayAlt.P.Ux5
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.SliceLastLevel.sz_gblocks {m p : B.Mat k r} (hm : m ∈ Nset k r) (hp : p ∈ Nset k r) (c : Fin r → ℂ)
    (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    (m * bigCell k r c μ * p).submatrix (szS k r) (szX k r) =
        m.submatrix (szS k r) (szS k r) * diagonal c * p.submatrix (szX k r) (szX k r) ∧
    (m * bigCell k r c μ * p).submatrix (szS k r) (szW k r) =
        m.submatrix (szS k r) (szS k r) * diagonal c * p.submatrix (szX k r) (szW k r) ∧
    (m * bigCell k r c μ * p).submatrix (szS k r) (szS k r) =
        m.submatrix (szS k r) (szS k r) * diagonal c * p.submatrix (szX k r) (szS k r) ∧
    (m * bigCell k r c μ * p).submatrix (szW k r) (szX k r) =
        m.submatrix (szW k r) (szS k r) * diagonal c * p.submatrix (szX k r) (szX k r) ∧
    (m * bigCell k r c μ * p).submatrix (szX k r) (szX k r) =
        m.submatrix (szX k r) (szS k r) * diagonal c * p.submatrix (szX k r) (szX k r) ∧
    (m * bigCell k r c μ * p).submatrix (szW k r) (szW k r) =
        m.submatrix (szW k r) (szS k r) * diagonal c * p.submatrix (szX k r) (szW k r) + μ := by sorry
