-- Prove2me | Theorems.hex_f3.hex_27.Thm_GlobalTheory_Eis_Conv_det_dg
-- name    : GlobalTheory.Eis.Conv.det_dg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:14:01.757128+00:00
-- url     : https://prove2.me/theorems/f327a281-a9fe-54b5-89ad-7d8793a10b92
-- title:
--   Conv: det dg
-- statement:
--   The Conv construction uses the det dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L241-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L241-L242

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {E A : Type} [Field E] [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.Eis.Conv.det_dg (s : Aˣ) (l : n → ℤ) : GeneralLinearGroup.det (dg s l) = ∏ i, s ^ l i := by sorry
