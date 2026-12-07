-- Prove2me | Theorems.hex_f6.hex_f2.Thm_GlobalTheory_T_thetaLiftUpwardsAdjoint_of_rapidDecay
-- name    : GlobalTheory.T.thetaLiftUpwardsAdjoint_of_rapidDecay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:03:29.998405+00:00
-- url     : https://prove2.me/theorems/f6f25833-3b72-5145-a0be-6db855ecd475
-- title:
--   T: theta Lift Upwards Adjoint of rapid Decay
-- statement:
--   The T construction uses the theta Lift Upwards Adjoint of rapid Decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLiftUpwardsAdjointOfRapidDecayStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLiftUpwardsAdjointOfRapidDecayStatement.lean#L11-L12

import Mathlib
import Definitions.hex_7a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftUpwardsAdjointOfRapidDecay
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftUpwardsAdjointOfRapidDecayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.thetaLiftUpwardsAdjoint_of_rapidDecay : GlobalTheory.Published.CuspRapidDecay → ∀ D : D7, UpAdj D := by sorry
