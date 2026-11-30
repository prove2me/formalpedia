-- Prove2me | Theorems.hex_e7.hex_25.Thm_GlobalTheory_CompanionTheory_DilFam_hasDerivAt_pt
-- name    : GlobalTheory.CompanionTheory.DilFam.hasDerivAt_pt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:47:16.333118+00:00
-- url     : https://prove2.me/theorems/e725356d-d94c-52d0-91c3-e6861f61d8af
-- title:
--   Dil Fam: has Deriv At pt
-- statement:
--   The Dil Fam construction uses the has Deriv At pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IteratedDerivGaussianExponentialAtZero.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IteratedDerivGaussianExponentialAtZero.lean#L19-L26

import Mathlib
import Definitions.hex_18.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobData
import Definitions.hex_2b.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivGaussianExponentialAtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DilFam
variable {m n : ℕ}

theorem GlobalTheory.CompanionTheory.DilFam.hasDerivAt_pt (X : Fin n → ℝ) (v : Fin m → Fin n → ℂ) (z : ℂ) (k : Fin m × Fin n × Bool) :
    HasDerivAt (fun w => pt X v w k) ((X k.2.1 : ℂ) * pt X v z k) z := by sorry
