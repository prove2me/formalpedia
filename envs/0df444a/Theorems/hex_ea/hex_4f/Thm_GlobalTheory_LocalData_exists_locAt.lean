-- Prove2me | Theorems.hex_ea.hex_4f.Thm_GlobalTheory_LocalData_exists_locAt
-- name    : GlobalTheory.LocalData.exists_locAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:24:40.23655+00:00
-- url     : https://prove2.me/theorems/ea4f2b3d-b0d9-5878-8e75-a330390e21ec
-- title:
--   Local Data: exists loc At
-- statement:
--   The Local Data construction uses the exists loc At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsContinuousPadic.lean#L221-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsContinuousPadic.lean#L221-L282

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

theorem GlobalTheory.LocalData.exists_locAt : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (sig : E →ₐ[F] E), Module.finrank F E = 2 → ∀ p : HeightOneSpectrum (𝓞 F), ∃ L : LocAt F E sig p, L.split = none := by sorry
