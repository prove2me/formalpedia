-- Prove2me | Theorems.hex_ea.hex_ce.Thm_GlobalTheory_CompanionTheory_Dblock_CartanCover_exists_lamOf
-- name    : GlobalTheory.CompanionTheory.Dblock.CartanCover.exists_lamOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:28:17.928152+00:00
-- url     : https://prove2.me/theorems/eace15ef-ce8b-56eb-b13d-54a49f605015
-- title:
--   Cartan Cover: exists lam Of
-- statement:
--   The Cartan Cover construction uses the exists lam Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CartanDecompositionCongruence.lean#L26-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CartanDecompositionCongruence.lean#L26-L50

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_55.hex_96.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CartanExists
import Definitions.hex_fc.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFractionRingInteger
import Definitions.hex_c9.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteCosetsPrincipalCongruence
import Definitions.hex_83.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CartanDecompositionCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Dblock GlobalTheory.CompanionTheory.Dblock.CartanCover

theorem GlobalTheory.CompanionTheory.Dblock.CartanCover.exists_lamOf (N : ℕ) (hN : 1 ≤ N) (a : Fin N → ℤ) (ha : Antitone a) :
    ∃ g : Fin (N - 1) → ℕ, ∀ i, Zls.lamOf g i = a i - a ⟨N - 1, by omega⟩ := by sorry
