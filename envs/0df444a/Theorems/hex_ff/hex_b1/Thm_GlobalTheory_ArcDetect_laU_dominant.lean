-- Prove2me | Theorems.hex_ff.hex_b1.Thm_GlobalTheory_ArcDetect_laU_dominant
-- name    : GlobalTheory.ArcDetect.laU_dominant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T23:28:23.858064+00:00
-- url     : https://prove2.me/theorems/ffb1cc8e-301c-5711-9e5c-11a97f238477
-- title:
--   Arc Detect: la U dominant
-- statement:
--   The Arc Detect construction uses the la U dominant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsFamilyMemberFunctionalNeZero.lean#L72-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsFamilyMemberFunctionalNeZero.lean#L72-L92

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_0c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecEqOfSecBCIdOne
import Definitions.hex_cf.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FreqRealNonnegIntegral
import Definitions.hex_91.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyUnifWitnessDataOfIsUnf
import Definitions.hex_24.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFjNeZeroAtSplitPoint
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TransvInOfHasPrinc
import Definitions.hex_af.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SumReCmTypeEqHalfTrace
import Definitions.hex_3d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmLettersIsLieBasisAlongArcStatement
import Definitions.hex_ee.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCoeffNeZeroOfFourierJacobiArcDatumStatement
import Definitions.hex_b7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCmArcDataAtSplitIsotropicPointStatement
import Definitions.hex_0b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFamilyMemberFunctionalNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcDetect
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.ArcDetect.laU_dominant {σ : c.F →+* ℂ} {r : ℕ} (U : Unf Xo c σ r) {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} (h : Dom a n)
    (k : U.Comp) : (U.X k).IsDominant (laU U a n k) := by sorry
