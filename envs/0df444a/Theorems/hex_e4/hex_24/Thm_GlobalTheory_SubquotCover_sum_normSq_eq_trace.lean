-- Prove2me | Theorems.hex_e4.hex_24.Thm_GlobalTheory_SubquotCover_sum_normSq_eq_trace
-- name    : GlobalTheory.SubquotCover.sum_normSq_eq_trace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:57:57.691833+00:00
-- url     : https://prove2.me/theorems/e424086a-96ca-5fd6-a790-245124eb7e85
-- title:
--   Subquot Cover: sum norm Sq eq trace
-- statement:
--   The Subquot Cover construction uses the sum norm Sq eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoveringRadiusHomSubquotientSublattice.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoveringRadiusHomSubquotientSublattice.lean#L12-L18

import Mathlib
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_8a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticePairVolumeBoundsStatement
import Definitions.hex_55.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_QuotientLatticeRealizedIsometricallyStatement
import Definitions.hex_8a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometricRealisationOfSublatticeStatement
import Definitions.hex_ab.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringRadiusHomSubquotientSublattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HN Formalism.HermitianLatticesTheory Matrix NumberField Finset
open GlobalTheory GlobalTheory.SubquotCover

theorem GlobalTheory.SubquotCover.sum_normSq_eq_trace {a b : Type} [Fintype a] [Fintype b] (M : Matrix a b ℂ) :
    ((∑ i, ∑ j, ‖M i j‖ ^ 2 : ℝ) : ℂ) = Matrix.trace (Mᴴ * M) := by sorry
