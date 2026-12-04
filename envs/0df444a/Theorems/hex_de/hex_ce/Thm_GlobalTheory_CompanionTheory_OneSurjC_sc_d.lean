-- Prove2me | Theorems.hex_de.hex_ce.Thm_GlobalTheory_CompanionTheory_OneSurjC_sc_d
-- name    : GlobalTheory.CompanionTheory.OneSurjC.sc_d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T14:34:55.78515+00:00
-- url     : https://prove2.me/theorems/deceba01-3cb0-5a1d-80a3-b648ae2a8563
-- title:
--   One Surj C: sc d
-- statement:
--   The One Surj C construction uses the sc d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L362-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L362-L372

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.OneSurjC.sc_d {A : Sy.{w} R ι} {B : Sy.{w'} R ι} {a : ℕ} (σ : ∀ S : Finset ι, S.Nonempty → ((B.K S).H a →ₗ[R] (A.K S).H a))
    (h2 : ∀ {S T : Finset ι} (h : S ⊆ T) hS hT x, σ T hT ((B.res h).mapH a x) = (A.res h).mapH a (σ S hS x))
    (p : ℕ) (g : (B.coh a).cech.X p) : sc σ (p + 1) ((B.coh a).cech.d p g) = (A.coh a).cech.d p (sc σ p g) := by sorry
