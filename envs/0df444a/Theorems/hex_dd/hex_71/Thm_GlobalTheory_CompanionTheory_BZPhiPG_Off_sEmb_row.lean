-- Prove2me | Theorems.hex_dd.hex_71.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Off_sEmb_row
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Off.sEmb_row
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:32:05.236209+00:00
-- url     : https://prove2.me/theorems/dd71efd5-69fa-584c-b452-774458077708
-- title:
--   Off: s Emb row
-- statement:
--   The Off construction uses the s Emb row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedEvaluationVanishingOnOpen.lean#L13-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedEvaluationVanishingOnOpen.lean#L13-L33

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_7c.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationVanishingOnOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Off
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.Off.sEmb_row (n : ℕ) (m : Mir k n) (j : Fin (n + 1 + 1)) :
    (((sEmb k n m : Mir k (n + 1)) : GL (Fin (n + 1 + 1)) k) : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) k)
      (Fin.castSucc (Fin.last n)) j = (1 : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) k) (Fin.castSucc (Fin.last n)) j := by sorry
