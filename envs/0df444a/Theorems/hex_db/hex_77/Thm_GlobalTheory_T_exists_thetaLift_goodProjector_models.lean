-- Prove2me | Theorems.hex_db.hex_77.Thm_GlobalTheory_T_exists_thetaLift_goodProjector_models
-- name    : GlobalTheory.T.exists_thetaLift_goodProjector_models
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:31:38.69102+00:00
-- url     : https://prove2.me/theorems/db774764-e85a-5c3e-8217-4ba8962bd198
-- title:
--   T: exists theta Lift good Projector models
-- statement:
--   The T construction uses the exists theta Lift good Projector models property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsThetaLiftGoodProjectorModelsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsThetaLiftGoodProjectorModelsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e4.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaLiftGoodProjectorModels
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_7d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaLiftGoodProjectorModelsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_thetaLift_goodProjector_models : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → R.IsFam → R.IsModels → R.tw_thF → R.ex_thF → R.ex_thG := by sorry
