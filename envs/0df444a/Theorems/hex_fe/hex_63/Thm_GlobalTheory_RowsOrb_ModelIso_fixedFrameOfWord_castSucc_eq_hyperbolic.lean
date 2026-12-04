-- Prove2me | Theorems.hex_fe.hex_63.Thm_GlobalTheory_RowsOrb_ModelIso_fixedFrameOfWord_castSucc_eq_hyperbolic
-- name    : GlobalTheory.RowsOrb.ModelIso.fixedFrameOfWord_castSucc_eq_hyperbolic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:55:50.361337+00:00
-- url     : https://prove2.me/theorems/fe63c648-3265-5a14-ac2b-557aaa6ef7cd
-- title:
--   Model Iso: fixed Frame Of Word cast Succ eq hyperbolic
-- statement:
--   The Model Iso construction uses the fixed Frame Of Word cast Succ eq hyperbolic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnisotropicOrthogonalIsometricDefiniteModel.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnisotropicOrthogonalIsometricDefiniteModel.lean#L14-L17

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_33.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicOrthogonalIsometricDefiniteModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.ModelIso
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem GlobalTheory.RowsOrb.ModelIso.fixedFrameOfWord_castSucc_eq_hyperbolic (a : Fin D.R.rS) : (GlobalTheory.TypeAsm.F0 X u).e a.castSucc = X.eX a := by sorry
