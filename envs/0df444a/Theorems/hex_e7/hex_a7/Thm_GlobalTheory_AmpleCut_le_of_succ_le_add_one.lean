-- Prove2me | Theorems.hex_e7.hex_a7.Thm_GlobalTheory_AmpleCut_le_of_succ_le_add_one
-- name    : GlobalTheory.AmpleCut.le_of_succ_le_add_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:05:22.241737+00:00
-- url     : https://prove2.me/theorems/e7a76677-2698-5fa6-9634-e72e7dcf2715
-- title:
--   Ample Cut: le of succ le add one
-- statement:
--   The Ample Cut construction uses the le of succ le add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIrreducibleCodimOneZeroAmpleSectionFibre.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIrreducibleCodimOneZeroAmpleSectionFibre.lean#L19-L28

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundlePowSectionsRationalFunctionsLociStatement
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_01.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimLeZeroFibreAffineOpenStatement
import Definitions.hex_31.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIrreducibleZeroSetSectionClosedIrreducibleStatement
import Definitions.hex_04.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIrreducibleCodimOneZeroAmpleSectionFibre
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
open GlobalTheory GlobalTheory.AmpleCut

theorem GlobalTheory.AmpleCut.le_of_succ_le_add_one {x : WithBot ℕ∞} {d : ℕ} (h : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ x + 1) :
    (d : WithBot ℕ∞) ≤ x := by sorry
