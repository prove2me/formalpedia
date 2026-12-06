-- Prove2me | Theorems.hex_fb.hex_5c.Thm_GlobalTheory_T_volume_negativeDefinite_eq_opposite
-- name    : GlobalTheory.T.volume_negativeDefinite_eq_opposite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:42:56.800814+00:00
-- url     : https://prove2.me/theorems/fb5c1c11-6d7c-56ba-84e4-e5e752c43bed
-- title:
--   T: volume negative Definite eq opposite
-- statement:
--   The T construction uses the volume negative Definite eq opposite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/VolumeNegativeDefiniteEqOppositeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/VolumeNegativeDefiniteEqOppositeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_81.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeNegativeDefiniteEqOpposite
import Definitions.hex_96.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NegGram
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeNegativeDefiniteEqOppositeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.volume_negativeDefinite_eq_opposite : ∀ D : D7, VolTie D → ∀ (W : HSpace D.host.E) (n : ℕ), W.SigOK → (∀ τ, W.sig τ = (0, n)) → D.vol W = D.vol (GlobalTheory.NegSpace.neg W) := by sorry
