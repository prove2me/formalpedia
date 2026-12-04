-- Prove2me | Theorems.hex_e6.hex_5b.Thm_PositivityTheory_RL_Up_atL_tprod
-- name    : PositivityTheory.RL.Up.atL_tprod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:41:55.965831+00:00
-- url     : https://prove2.me/theorems/e65b39f4-c723-5761-9a00-a6d5cc9b7694
-- title:
--   Up: at L tprod
-- statement:
--   The Up construction uses the at L tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieH.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieH.lean#L23-L30

import Mathlib
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_52.hex_55.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical Real
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift Complex MvPolynomial
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
omit [Fintype ι]

theorem PositivityTheory.RL.Up.atL_tprod (w : ι) (L : Module.End ℂ V) (x : ι → V) :
    atL w L (PiTensorProduct.tprod ℂ x) = PiTensorProduct.tprod ℂ (Function.update x w (L (x w))) := by sorry
