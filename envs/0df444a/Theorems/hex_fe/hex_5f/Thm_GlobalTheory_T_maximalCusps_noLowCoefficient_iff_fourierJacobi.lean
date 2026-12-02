-- Prove2me | Theorems.hex_fe.hex_5f.Thm_GlobalTheory_T_maximalCusps_noLowCoefficient_iff_fourierJacobi
-- name    : GlobalTheory.T.maximalCusps_noLowCoefficient_iff_fourierJacobi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:22:23.328331+00:00
-- url     : https://prove2.me/theorems/fe5f670a-f773-549b-ac0f-e6f6fd9a1e77
-- title:
--   T: maximal Cusps no Low Coefficient iff fourier Jacobi
-- statement:
--   The T construction uses the maximal Cusps no Low Coefficient iff fourier Jacobi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MaximalCuspsNoLowCoefficientIffFourierJacobiStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MaximalCuspsNoLowCoefficientIffFourierJacobiStatement.lean#L7-L8

import Mathlib
import Definitions.hex_75.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaximalCuspsNoLowCoefficientIffFourierJacobi
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_7f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaximalCuspsNoLowCoefficientIffFourierJacobiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions GlobalTheory.ArcCM GlobalTheory.Shares
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.maximalCusps_noLowCoefficient_iff_fourierJacobi : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ), InR D j → ∀ (ka : WeightFamilies.Wt D j) (CR Tt cc : ℝ), TieMaxCuspSt h j CR Tt cc ka := by sorry
