-- Prove2me | Theorems.hex_f6.hex_95.Thm_GlobalTheory_Decompl_mem_fixSub
-- name    : GlobalTheory.Decompl.mem_fixSub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T14:59:45.04649+00:00
-- url     : https://prove2.me/theorems/f695ec92-8406-5ea1-84de-d059bfba2c70
-- title:
--   Decompl: mem fix Sub
-- statement:
--   The Decompl construction uses the mem fix Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroEqZeroIff.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroEqZeroIff.lean#L86-L89

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Decompl
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Decompl.mem_fixSub {P : LocPrime l} {AI : LocAinf l P} {LL : FinExt l} {H : Set (GQ l)}
    {x : RW LL} : x ∈ fixSub AI LL H ↔ ∀ g ∈ H, AI.gRW LL g x = x := by sorry
