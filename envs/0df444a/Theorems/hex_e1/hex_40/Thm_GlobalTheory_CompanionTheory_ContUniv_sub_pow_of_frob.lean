-- Prove2me | Theorems.hex_e1.hex_40.Thm_GlobalTheory_CompanionTheory_ContUniv_sub_pow_of_frob
-- name    : GlobalTheory.CompanionTheory.ContUniv.sub_pow_of_frob
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:42:29.838434+00:00
-- url     : https://prove2.me/theorems/e140af30-52c0-574f-a746-cf685de98e91
-- title:
--   Cont Univ: sub pow of frob
-- statement:
--   The Cont Univ construction uses the sub pow of frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SharpEpsilonRootIdempotentSum.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SharpEpsilonRootIdempotentSum.lean#L28-L33

import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_da.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SharpEpsilonRootIdempotentSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} {R : Type} [CommRing R] (φ : R →+* R)

theorem GlobalTheory.CompanionTheory.ContUniv.sub_pow_of_frob (hφ : ∀ x, φ x = x ^ l) (a b : R) (N : ℕ) :
    (a - b) ^ l ^ N = a ^ l ^ N - b ^ l ^ N := by sorry
