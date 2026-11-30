-- Prove2me | Theorems.hex_f3.hex_ea.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Conj_wGL_conj_mulVec
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Conj.wGL_conj_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:12:20.64357+00:00
-- url     : https://prove2.me/theorems/f3ea9fb8-a519-52e2-a917-1b2d041fb23f
-- title:
--   Conj: w GL conj mul Vec
-- statement:
--   The Conj construction uses the w GL conj mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFactorizationCharacterTrivial.lean#L62-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFactorizationCharacterTrivial.lean#L62-L68

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
import Definitions.hex_eb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentFactorizationCharacterTrivial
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Conj
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.Conj.wGL_conj_mulVec (i t : ℕ) (M : GL (Fin ((i + 1) + t + 1)) k) (u : Fin ((i + 1) + t + 1) → k)
    (a : Fin ((i + 1) + t + 1)) :
    ((wGL k i t * M * (wGL k i t)⁻¹ : GL (Fin ((i + 1) + t + 1)) k).val.mulVec u) (piPerm i t a) =
      (M.val.mulVec (u ∘ piPerm i t)) a := by sorry
