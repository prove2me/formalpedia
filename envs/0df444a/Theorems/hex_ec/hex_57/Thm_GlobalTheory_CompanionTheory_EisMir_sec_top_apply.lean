-- Prove2me | Theorems.hex_ec.hex_57.Thm_GlobalTheory_CompanionTheory_EisMir_sec_top_apply
-- name    : GlobalTheory.CompanionTheory.EisMir.sec_top_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:01:03.289125+00:00
-- url     : https://prove2.me/theorems/ec5763fd-0e21-5768-94b8-e599338a68a3
-- title:
--   Eis Mir: sec top apply
-- statement:
--   The Eis Mir construction uses the sec top apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicGeneration.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicGeneration.lean#L30-L35

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_e5.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicGeneration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.RgEis PositivityTheory.RgEis.MG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisMir

theorem GlobalTheory.CompanionTheory.EisMir.sec_top_apply {G : Type} [Group G] [TopologicalSpace G] {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℂ W] (K : Subgroup G) (ρ : K →* (W →L[ℂ] W)) (g : G) (w : W)
    (hw : ∀ r : K, ρ r w = w) : sec K ⊤ (1 : G → ℂ) ρ g w = w := by sorry
