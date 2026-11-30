-- Prove2me | Theorems.hex_fd.hex_43.Thm_GlobalTheory_IwaInt_inV_iff
-- name    : GlobalTheory.IwaInt.inV_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:10:28.717143+00:00
-- url     : https://prove2.me/theorems/fd43b1ac-cc04-54bb-b520-cdd86244f318
-- title:
--   Iwa Int: in V iff
-- statement:
--   The Iwa Int construction uses the in V iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralEquivariantLeftInvariant.lean#L390-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralEquivariantLeftInvariant.lean#L390-L395

import Mathlib
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstSecondCountableSub
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralEquivariantLeftInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.Dec GlobalTheory.IwaInt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.IwaInt
open Formalism.REAL
variable {n : ℕ}

theorem GlobalTheory.IwaInt.inV_iff (ε : Fin n → Bool) (x : Matrix (Fin n) (Fin n) ℂ) :
    emb (pV ε) (crd (pV ε) x) = x ↔ x * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * x := by sorry
