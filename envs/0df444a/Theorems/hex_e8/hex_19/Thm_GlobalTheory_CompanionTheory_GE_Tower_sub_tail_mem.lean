-- Prove2me | Theorems.hex_e8.hex_19.Thm_GlobalTheory_CompanionTheory_GE_Tower_sub_tail_mem
-- name    : GlobalTheory.CompanionTheory.GE.Tower.sub_tail_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:00:05.815234+00:00
-- url     : https://prove2.me/theorems/e819f833-749c-5309-9ffc-2fc4ea0f5253
-- title:
--   Tower: sub tail mem
-- statement:
--   The Tower construction uses the sub tail mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousLiftAdicFiltration.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousLiftAdicFiltration.lean#L13-L26

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_63.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousLiftAdicFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Tower
variable {R : Type} [CommRing R] {N : ℕ}

theorem GlobalTheory.CompanionTheory.GE.Tower.sub_tail_mem (I : Ideal R) (e : ℕ) (G : ℕ → MvPolynomial (Fin (N + 1)) R)
    (hd : ∀ i, G i - G (i + 1) ∈
      (I ^ (e + i + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R)) (m k : ℕ) :
    G m - G (m + k) ∈ (I ^ (e + m + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R) := by sorry
