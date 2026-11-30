-- Prove2me | Theorems.hex_f2.hex_75.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Cells_glEmb_castSucc_castSucc
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Cells.glEmb_castSucc_castSucc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:25:01.11108+00:00
-- url     : https://prove2.me/theorems/f275391c-fd8f-51b9-b334-b75f9df8c481
-- title:
--   Cells: gl Emb cast Succ cast Succ
-- statement:
--   The Cells construction uses the gl Emb cast Succ cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicDoubleCosetDecomposition.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicDoubleCosetDecomposition.lean#L78-L81

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Cells
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.Cells.glEmb_castSucc_castSucc (n : ℕ) (g : GL (Fin n) k) (r c : Fin n) :
    (glEmb k n g).val (Fin.castSucc r) (Fin.castSucc c) = g.val r c := by sorry
