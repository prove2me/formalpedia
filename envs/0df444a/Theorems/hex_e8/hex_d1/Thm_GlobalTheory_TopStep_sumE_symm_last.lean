-- Prove2me | Theorems.hex_e8.hex_d1.Thm_GlobalTheory_TopStep_sumE_symm_last
-- name    : GlobalTheory.TopStep.sumE_symm_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:48:20.346661+00:00
-- url     : https://prove2.me/theorems/e8d1108f-2878-5996-b527-57de56ed2f5e
-- title:
--   Top Step: sum E symm last
-- statement:
--   The Top Step construction uses the sum E symm last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/RedPEqZeroOfDiv.lean#L333-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/RedPEqZeroOfDiv.lean#L333-L336

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {E : Type} [Field E] {N n : ℕ} (hN : N = n + 1)

theorem GlobalTheory.TopStep.sumE_symm_last (g : Sp E n ≃ₗ[E] Sp E n) (t : Eˣ) (x : Sp E N) :
    (sumE hN g t).symm x (Br.iL hN) = (t : E)⁻¹ * x (Br.iL hN) := by sorry
