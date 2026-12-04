-- Prove2me | Theorems.hex_e4.hex_e5.Thm_GlobalTheory_CompanionTheory_GunrNuBound_bf_single
-- name    : GlobalTheory.CompanionTheory.GunrNuBound.bf_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:13:04.254828+00:00
-- url     : https://prove2.me/theorems/e4e51577-6384-5237-98db-ab840b4877b0
-- title:
--   Gunr Nu Bound: bf single
-- statement:
--   The Gunr Nu Bound construction uses the bf single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityBoundUnramified.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityBoundUnramified.lean#L43-L51

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_48.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardHermitianMatricesModPow
import Definitions.hex_58.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityBoundUnramified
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

theorem GlobalTheory.CompanionTheory.GunrNuBound.bf_single (σ : R →+* R) {n : ℕ} (H : Matrix (Fin n) (Fin n) R) (a b : Fin n) (s t : R) :
    bf σ H (Pi.single a s) (Pi.single b t) = s * H a b * σ t := by sorry
