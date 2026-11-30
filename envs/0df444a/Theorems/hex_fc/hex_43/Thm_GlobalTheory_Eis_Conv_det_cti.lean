-- Prove2me | Theorems.hex_fc.hex_43.Thm_GlobalTheory_Eis_Conv_det_cti
-- name    : GlobalTheory.Eis.Conv.det_cti
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:23:44.789276+00:00
-- url     : https://prove2.me/theorems/fc43cedb-f001-53d1-a0bc-c0a93ad02d82
-- title:
--   Conv: det cti
-- statement:
--   The Conv construction uses the det cti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L244-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L244-L246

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

theorem GlobalTheory.Eis.Conv.det_cti (σ : A →+* A) (g : GL n A) :
    GeneralLinearGroup.det (cti σ g) = Units.map σ.toMonoidHom (GeneralLinearGroup.det g⁻¹) := by sorry
