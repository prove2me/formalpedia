-- Prove2me | Theorems.hex_f7.hex_0b.Thm_GlobalTheory_InverseHalfDifferent_emb_injective
-- name    : GlobalTheory.InverseHalfDifferent.emb_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:10:12.729224+00:00
-- url     : https://prove2.me/theorems/f70b4650-9d15-50ff-9a71-a113c57409e8
-- title:
--   Inverse Half Different: emb injective
-- statement:
--   The Inverse Half Different construction uses the emb injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntegersMemInverseHalfDifferent.lean#L76-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntegersMemInverseHalfDifferent.lean#L76-L83

import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegersMemInverseHalfDifferent
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_93.Thm_Formalism_FrobeniusOrbits_OrbitSg_emb_injective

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

theorem GlobalTheory.InverseHalfDifferent.emb_injective {R : Ranks} (H : Host R) : Function.Injective H.emb := by sorry
