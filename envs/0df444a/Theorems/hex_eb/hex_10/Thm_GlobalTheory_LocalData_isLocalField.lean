-- Prove2me | Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
-- name    : GlobalTheory.LocalData.isLocalField
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:24:34.101725+00:00
-- url     : https://prove2.me/theorems/eb1055fb-9683-506f-bc25-4af876dc830e
-- title:
--   Local Data: is Local Field
-- statement:
--   The Local Data construction uses the is Local Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsContinuousPadic.lean#L194-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsContinuousPadic.lean#L194-L206

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S.Loc NumberField IsDedekindDomain ValuativeRel Topology Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocalData
variable {F : Type} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.LocalData.isLocalField : letI := complRel p; IsNonarchimedeanLocalField (p.adicCompletion F) := by sorry
