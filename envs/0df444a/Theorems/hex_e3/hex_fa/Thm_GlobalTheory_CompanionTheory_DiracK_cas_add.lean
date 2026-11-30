-- Prove2me | Theorems.hex_e3.hex_fa.Thm_GlobalTheory_CompanionTheory_DiracK_cas_add
-- name    : GlobalTheory.CompanionTheory.DiracK.cas_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:05:47.183459+00:00
-- url     : https://prove2.me/theorems/e3fa7cf9-b784-584b-92c3-e3bc1f87f9b5
-- title:
--   Dirac K: cas add
-- statement:
--   The Dirac K construction uses the cas add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L531-L542
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L531-L542

import Mathlib
import Definitions.hex_08.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LftMulRgt
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiracK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ} {R : Type} [Ring R]

theorem GlobalTheory.CompanionTheory.DiracK.cas_add (k s : Fin n → Fin n → R) (h : ∀ a b c d, k a b * s c d = s c d * k a b) :
    Formalism.REAL.Cas (fun a b => k a b + s a b) =
      Formalism.REAL.Cas k + 2 * (∑ a, ∑ b, k a b * s b a) + Formalism.REAL.Cas s := by sorry
