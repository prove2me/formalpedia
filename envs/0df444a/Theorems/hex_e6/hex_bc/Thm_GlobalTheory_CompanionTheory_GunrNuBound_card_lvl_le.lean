-- Prove2me | Theorems.hex_e6.hex_bc.Thm_GlobalTheory_CompanionTheory_GunrNuBound_card_lvl_le
-- name    : GlobalTheory.CompanionTheory.GunrNuBound.card_lvl_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:11:56.99565+00:00
-- url     : https://prove2.me/theorems/e6bcacfc-4c28-53d6-b377-80c4d59a3266
-- title:
--   Gunr Nu Bound: card lvl le
-- statement:
--   The Gunr Nu Bound construction uses the card lvl le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityBoundUnramified.lean#L154-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityBoundUnramified.lean#L154-L183

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_48.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardHermitianMatricesModPow
import Definitions.hex_58.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityBoundUnramified
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.PfSWUS.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrNuBound
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.GunrNuBound.card_lvl_le {σ : R →+* R} {ϖ : R} {q : ℕ} {ε : ℤ} (h : IsUnrQuad R σ ϖ q ε) {n j k : ℕ}
    (hjk : j ≤ k) (S : Finset (hermMod σ ϖ n k)) (hS : ∀ B ∈ S, B.1 ∈ lvl σ ϖ n k j) :
    S.card ≤ q ^ (j * n ^ 2) := by sorry
