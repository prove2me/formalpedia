-- Prove2me | Theorems.hex_fc.hex_9d.Thm_GlobalTheory_CompanionTheory_TowerExt_eq_zero_of_baseChange_pr
-- name    : GlobalTheory.CompanionTheory.TowerExt.eq_zero_of_baseChange_pr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:49:24.519793+00:00
-- url     : https://prove2.me/theorems/fc9dd203-ec92-5f5b-8aed-2a86d7a1d7c4
-- title:
--   Tower Ext: eq zero of base Change pr
-- statement:
--   The Tower Ext construction uses the eq zero of base Change pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlatBaseChangeLimitSystem.lean#L101-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlatBaseChangeLimitSystem.lean#L101-L108

import Mathlib
import Definitions.hex_14.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_TwistedRepresentations_Tens
import Definitions.hex_eb.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdicCompleteTensorFiniteStatement
import Definitions.hex_34.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeLimitSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison CrystallineSemistableComparison.Tw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerExt
variable {W : Type} [CommRing W] (l : ℕ) (S : Sys.{1} W) (A : Type) [CommRing A] [Algebra W A]

theorem GlobalTheory.CompanionTheory.TowerExt.eq_zero_of_baseChange_pr [Module.Flat W A]
    [IsHausdorff (Ideal.span {(l : A)}) (A ⊗[W] S.lim)]
    (hkill : ∀ n (x : S.M n), ((l : W) ^ n) • x = 0)
    (hker : ∀ n (x : S.lim), x.1 n = 0 → ∃ y : S.lim, x = ((l : W) ^ n) • y)
    (w : A ⊗[W] S.lim) (hw : ∀ n, (pr S n).baseChange A w = 0) : w = 0 := by sorry
