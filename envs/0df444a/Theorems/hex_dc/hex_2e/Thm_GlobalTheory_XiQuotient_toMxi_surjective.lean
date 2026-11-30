-- Prove2me | Theorems.hex_dc.hex_2e.Thm_GlobalTheory_XiQuotient_toMxi_surjective
-- name    : GlobalTheory.XiQuotient.toMxi_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:57:17.52572+00:00
-- url     : https://prove2.me/theorems/dc2ede63-4cac-4ed9-80d9-f1d902b61e58
-- title:
--   Xi Quotient: to Mxi surjective
-- statement:
--   The Xi Quotient construction uses the to Mxi surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TensorQuotientTorsionFreeComplete.lean#L206-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TensorQuotientTorsionFreeComplete.lean#L206-L208

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.XiQuotient
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)

theorem GlobalTheory.XiQuotient.toMxi_surjective (a : ℤ) : Function.Surjective (toMxi AI a) := by sorry
