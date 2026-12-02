-- Prove2me | Theorems.hex_dc.hex_7d.Thm_GlobalTheory_CompanionTheory_TorusCh_Signs_sLe_single
-- name    : GlobalTheory.CompanionTheory.TorusCh.Signs.sLe_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:13.261063+00:00
-- url     : https://prove2.me/theorems/dc7dcb47-7a95-512d-bfab-d9da41be5ed0
-- title:
--   Signs: s Le single
-- statement:
--   The Signs construction uses the s Le single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLatticeDecomposition.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLatticeDecomposition.lean#L23-L28

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_fb.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLatticeDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh GlobalTheory.CompanionTheory.TorusCh.Signs

theorem GlobalTheory.CompanionTheory.TorusCh.Signs.sLe_single {m : ℕ} (e : Fin m → SignType) (j : Fin m) : SLe (Pi.single j (e j)) e := by sorry
