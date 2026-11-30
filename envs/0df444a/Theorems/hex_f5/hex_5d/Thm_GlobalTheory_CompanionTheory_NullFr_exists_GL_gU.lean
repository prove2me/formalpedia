-- Prove2me | Theorems.hex_f5.hex_5d.Thm_GlobalTheory_CompanionTheory_NullFr_exists_GL_gU
-- name    : GlobalTheory.CompanionTheory.NullFr.exists_GL_gU
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:37:41.902618+00:00
-- url     : https://prove2.me/theorems/f55d25fd-d5de-5a73-8ecc-914e61e13b87
-- title:
--   Null Fr: exists GL g U
-- statement:
--   The Null Fr construction uses the exists GL g U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GUEqOneAdd.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GUEqOneAdd.lean#L20-L27

import Mathlib
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_9d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GUEqOneAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr

theorem GlobalTheory.CompanionTheory.NullFr.exists_GL_gU : ∀ {A : Type} [CommRing A] {t : ℕ} (i : Fin t) (c₀ : Fin t → A) (_ : c₀ i = 0),
    ∃ g : GL (Fin t) A, g.1 = gU i c₀ ∧ Matrix.GeneralLinearGroup.det g = 1 := by sorry
