-- Prove2me | Theorems.hex_f9.hex_53.Thm_GlobalTheory_InverseHalfDifferent_embT_injective
-- name    : GlobalTheory.InverseHalfDifferent.embT_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:11:43.359533+00:00
-- url     : https://prove2.me/theorems/f953ddf3-5267-5d43-b582-dbd0e0a43865
-- title:
--   Inverse Half Different: emb T injective
-- statement:
--   The Inverse Half Different construction uses the emb T injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntegersMemInverseHalfDifferent.lean#L85-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntegersMemInverseHalfDifferent.lean#L85-L87

import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegersMemInverseHalfDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.InverseHalfDifferent
open Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric

theorem GlobalTheory.InverseHalfDifferent.embT_injective (D : D7) : Function.Injective (embT D) := by sorry
