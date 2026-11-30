-- Prove2me | Theorems.hex_f8.hex_ce.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_lowerRightBlock_parabolic_mul
-- name    : GlobalTheory.CompanionTheory.Jp.AltPf.lowerRightBlock_parabolic_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:53:30.940475+00:00
-- url     : https://prove2.me/theorems/f8cebc53-7086-528c-a086-b661ebc116f4
-- title:
--   Alt Pf: lower Right Block parabolic mul
-- statement:
--   The Alt Pf construction uses the lower Right Block parabolic mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L36-L43

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.Jp.AltPf.lowerRightBlock_parabolic_mul {k : Type} [Field k] (a d : GL (Fin n) k) (b : Matrix (Fin n) (Fin n) k)
    (g : GL (Ix n) k) : dBlk (pM a d b * g) = d.1 * dBlk g := by sorry
