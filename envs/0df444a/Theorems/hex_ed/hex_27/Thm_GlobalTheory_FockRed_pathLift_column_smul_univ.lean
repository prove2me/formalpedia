-- Prove2me | Theorems.hex_ed.hex_27.Thm_GlobalTheory_FockRed_pathLift_column_smul_univ
-- name    : GlobalTheory.FockRed.pathLift_column_smul_univ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:07:21.89475+00:00
-- url     : https://prove2.me/theorems/ed270c04-b478-5ced-b7ce-ef133a2d595d
-- title:
--   Fock Red: path Lift column smul univ
-- statement:
--   The Fock Red construction uses the path Lift column smul univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PeriodReductionToFockVectorsLargeDepth.lean#L75-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PeriodReductionToFockVectorsLargeDepth.lean#L75-L84

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_73.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowUnfoldingBasicHypothesesStatement
import Definitions.hex_f3.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovedVectorsAreCombinationsOfVacuaOfLargeDepthStatement
import Definitions.hex_5d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnRealDatumFockCombinationLargeDepthStatement
import Definitions.hex_43.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestCellValueOfStepsLargeDepth
import Definitions.hex_92.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefinitePeriodDependsOnProductFunction
import Definitions.hex_a6.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PeriodReductionToFockVectorsLargeDepth
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_c4.hex_1e.Thm_GlobalTheory_OddRank_col

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockRed
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}

theorem GlobalTheory.FockRed.pathLift_column_smul_univ (W : G.Weil) (M : Vol G) (t : T) : ∀ (n : ℕ) (s : Fin n → ℂ) (g : ∀ j : Fin n, Sch G (.col t j))
    (φ : Fn G (.top 0)), liftP W M (colPath t n) (colFam t n fun j => s j • g j) φ =
      (∏ j, s j) • liftP W M (colPath t n) (colFam t n g) φ
  := by sorry
