-- Prove2me | Theorems.hex_dd.hex_7d.Thm_GlobalTheory_Diag_PG_lemmaPG_record
-- name    : GlobalTheory.Diag.PG.lemmaPG_record
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:17:46.792992+00:00
-- url     : https://prove2.me/theorems/dd7d5277-c9d3-5083-b6a9-2313f39b9a88
-- title:
--   PG: lemma PG record
-- statement:
--   The PG construction uses the lemma PG record property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiagonalHypothesesOfRowsAndWindow.lean#L17-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiagonalHypothesesOfRowsAndWindow.lean#L17-L80

import Mathlib
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_44.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFam
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_75.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LevelPrimesSizeBoundsColumnDimensionStatement
import Definitions.hex_57.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoLeRootDiscriminantAndSplitArithmeticConditionStatement
import Definitions.hex_f1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DataConditionsOfGlobalAndRealRowsStatement
import Definitions.hex_c2.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HypothesesOfGlobalRowsAndNodesStatement
import Definitions.hex_c5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalRankNumberBoundsRankClausesFirstHalfStatement
import Definitions.hex_a0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PgFrameAtRecord
import Definitions.hex_0a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiagonalHypothesesOfRowsAndWindow
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S GlobalTheory.Diag.PG
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG

theorem GlobalTheory.Diag.PG.lemmaPG_record : Formalism.HermitianLatticesTheory.SiegelMassRatio → Formalism.L2.SG.Pf.SzHypFD.DsigHC → ∀ eps CD : ℝ, 0 < eps → eps < 1 / 52 → 3 ≤ CD → ∀ C' Cl Cg C : ℝ, 40 ≤ Cl → Cl ≤ CD → ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (D : D7) (large₂ : SizeData₂ D), large₂.sc.L = x ^ eps → 8 * large₂.CGam ≤ C' → Ties D → LocalBesselAndTopKernel.FamilyMidVolume D → Glob0 D x eps CD Cg → Nodes D x eps → DuWin D 3 → AdmissibleBoundsFromSource.hyp D large₂ 3 C' Cl Cg (1 / 4) 3 (1 / 2) (4 * Cg + 13) ∧ Formalism.L2.SG.RowsConc.TFrameAt D ∧ C * large₂.sc.L ≤ (D.R.m : ℝ) - 1 ∧ C ≤ (D.R.k : ℝ) := by sorry
