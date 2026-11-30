-- Prove2me | Theorems.hex_f7.hex_cb.Thm_GlobalTheory_LoopC_BetaUniq_exists_sub_smul_mem_orth
-- name    : GlobalTheory.LoopC.BetaUniq.exists_sub_smul_mem_orth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:35:19.981795+00:00
-- url     : https://prove2.me/theorems/f7cb7c7e-303e-52a1-9a26-4895a6c4e75e
-- title:
--   Beta Uniq: exists sub smul mem orth
-- statement:
--   The Beta Uniq construction uses the exists sub smul mem orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PairIsometryUniqueOnOrthModIsotropic.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PairIsometryUniqueOnOrthModIsotropic.lean#L49-L58

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_7b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDenominatorOfFg
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_a7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairIsometryUniqueOnOrthModIsotropic
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.BetaUniq
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem GlobalTheory.LoopC.BetaUniq.exists_sub_smul_mem_orth {r : ℕ} {T' : E} (A : LFlag S r T') (hT : T' ≠ 0) :
    ∀ x ∈ orth S (Xsp A), ∃ a : E, x - a • A.fl.z ∈ orth S (Xplus A) := by sorry
