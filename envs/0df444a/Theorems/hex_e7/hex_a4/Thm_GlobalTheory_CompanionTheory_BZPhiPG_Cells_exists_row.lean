-- Prove2me | Theorems.hex_e7.hex_a4.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Cells_exists_row
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Cells.exists_row
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:25:20.503296+00:00
-- url     : https://prove2.me/theorems/e7a4fbd1-32a9-5fc8-9b4b-21960cd69050
-- title:
--   Cells: exists row
-- statement:
--   The Cells construction uses the exists row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicDoubleCosetDecomposition.lean#L15-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicDoubleCosetDecomposition.lean#L15-L52

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
import Theorems.hex_5c.hex_bb.Thm_Formalism_LogVandermondeBounds_StandardLattice_exists_row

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

theorem GlobalTheory.CompanionTheory.BZPhiPG.Cells.exists_row {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → Prop) (ρ : ι → k) (c j : ι)
    (hc : ρ c ≠ 0) (hcj : s c ↔ s j) (hρ : ¬ s j → ∀ x, s x → ρ x = 0) :
    ∃ B : GL ι k, (B : Matrix ι ι k) j = ρ ∧ ∀ r x, ¬ s r → s x → (B : Matrix ι ι k) r x = 0 := by sorry
