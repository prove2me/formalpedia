-- Prove2me | Theorems.hex_e2.hex_3a.Thm_GlobalTheory_ExpFrame_embeds_red
-- name    : GlobalTheory.ExpFrame.embeds_red
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T09:17:15.487837+00:00
-- url     : https://prove2.me/theorems/e23a7f06-452c-5cb4-b557-310fc0a16705
-- title:
--   Exp Frame: embeds red
-- statement:
--   The Exp Frame construction uses the embeds red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LiftFrameEmbeddingBase.lean#L61-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LiftFrameEmbeddingBase.lean#L61-L79

import Mathlib
import Definitions.hex_36.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SumExpSt
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_27.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLevFnPow
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_47.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LiftFrameEmbeddingBase
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpFrame
open Formalism.CohomologicalDescent.DepthNonnegative
variable (O : Type) [CommRing O] (N : ℕ) {ι : Type} [DecidableEq ι] (lam : ι → ℕ → ℕ) (ϖ : O)
attribute [local instance] GlobalTheory.ExpFrame.algRing
set_option synthInstance.maxHeartbeats 200000

theorem GlobalTheory.ExpFrame.embeds_red [Fintype ι] : Embeds O N lam lam ϖ (NablaT O N lam ⧸ redKer O N lam ϖ) := by sorry
