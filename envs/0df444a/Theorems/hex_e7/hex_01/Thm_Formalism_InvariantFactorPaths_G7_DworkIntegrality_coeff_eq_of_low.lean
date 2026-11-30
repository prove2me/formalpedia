-- Prove2me | Theorems.hex_e7.hex_01.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_coeff_eq_of_low
-- name    : Formalism.InvariantFactorPaths.G7.DworkIntegrality.coeff_eq_of_low
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:24:32.315433+00:00
-- url     : https://prove2.me/theorems/e70139d7-aa05-4683-bcf0-20f16655fdc7
-- title:
--   Dwork Integrality: coeff eq of low
-- statement:
--   The Dwork Integrality construction uses the coeff eq of low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/LocalComponentGL.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/LocalComponentGL.lean#L113-L116

import Mathlib
import Definitions.hex_28.hex_74.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_CyclicPowerClassOfExpEquiv
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_a5.hex_0f.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartB
import Definitions.hex_b3.hex_c7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LocalComponentGL
import Theorems.hex_db.hex_c9.Thm_Formalism_FG_SolveVAux_low_add
import Theorems.hex_04.hex_a6.Thm_Formalism_FG_SolveVAux_low_mono
import Theorems.hex_c4.hex_56.Thm_Formalism_FG_SolveVAux_low_mul
import Theorems.hex_07.hex_cf.Thm_Formalism_FG_SolveVAux_low_neg
import Theorems.hex_14.hex_21.Thm_Formalism_FG_SolveVAux_low_one_iff
import Theorems.hex_e4.hex_18.Thm_Formalism_FG_SolveVAux_low_pow
import Theorems.hex_45.hex_d9.Thm_Formalism_FG_SolveVAux_low_sub
import Theorems.hex_5d.hex_9b.Thm_Formalism_FG_SolveVAux_low_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.FG.SolveVAux (Low low_zero low_mono low_add low_sub low_neg low_mul low_pow low_one_iff)
open Formalism.InvariantFactorPaths.G7.DworkIntegrality
variable {K ι : Type} [Field K] [Finite ι]
omit [Finite ι]

theorem Formalism.InvariantFactorPaths.G7.DworkIntegrality.coeff_eq_of_low {X Y : MvPowerSeries ι K} {d : ℕ} (h : Low (d + 1) (X - Y))
    {m : ι →₀ ℕ} (hm : m.degree = d) : MvPowerSeries.coeff m X = MvPowerSeries.coeff m Y := by sorry
