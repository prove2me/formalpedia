-- Prove2me | Theorems.hex_df.hex_f0.Thm_GlobalTheory_CompanionTheory_RswNoFrame_gram_sum
-- name    : GlobalTheory.CompanionTheory.RswNoFrame.gram_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:33:06.128229+00:00
-- url     : https://prove2.me/theorems/dff0186b-7b85-5c80-b1f0-4c1d9d7b7afb
-- title:
--   Rsw No Frame: gram sum
-- statement:
--   The Rsw No Frame construction uses the gram sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L62-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L62-L75

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsGlIsometryCompEqOfNondegenerate
import Definitions.hex_d4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongrOverOfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswNoFrame
variable {R : Type*} [CommRing R] (c : R →+* R)
variable {c}

theorem GlobalTheory.CompanionTheory.RswNoFrame.gram_sum (hc : ∀ x, c (c x) = x) {N r t : ℕ} {G : Matrix (Fin N) (Fin N) R} (hG : st c G = G)
    {b : Matrix (Fin r) (Fin r) R} {x : Matrix (Fin N) (Fin r) R} {y u : Matrix (Fin N) (Fin t) R}
    (hyy : st c y * G * y = 0) (huu : st c u * G * u = 0) (huy : st c u * G * y = 1)
    (hyx : st c y * G * x = 0) (hux : st c u * G * x = 0) (hx : st c x * G * x = b) :
    st c (fromCols (fromCols y u) x) * G * fromCols (fromCols y u) x = hsum t b := by sorry
