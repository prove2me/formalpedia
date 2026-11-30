-- Prove2me | Theorems.hex_f7.hex_4a.Thm_GlobalTheory_Mean4_shapeT_of_wallBd
-- name    : GlobalTheory.Mean4.shapeT_of_wallBd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:45:05.624134+00:00
-- url     : https://prove2.me/theorems/f74af783-83ed-523d-be72-d0fbc9c4ef42
-- title:
--   Mean4: shape T of wall Bd
-- statement:
--   The Mean4 construction uses the shape T of wall Bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShapeOfAntisymmetricFamily.lean#L12-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShapeOfAntisymmetricFamily.lean#L12-L50

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_60.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormOfFunctional
import Definitions.hex_d0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproximationByDiscriminantMultipleStatement
import Definitions.hex_db.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeOfAntisymmetricFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.shapeT_of_wallBd (D : D7) (Y : ShimX D.what₂.Tau) (Φ : ℝ → Fn Y) (hh : Fn Y) (hvol : 0 < Y.vol)
    (hanti : Antisym Φ hh) (hfl : FlagHt D.what₂.Tau Y.N hh) (hw : WallBd Φ) : ShapeT Φ hh := by sorry
