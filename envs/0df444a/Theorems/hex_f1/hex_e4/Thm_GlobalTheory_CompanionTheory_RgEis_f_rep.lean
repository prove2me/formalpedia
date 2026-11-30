-- Prove2me | Theorems.hex_f1.hex_e4.Thm_GlobalTheory_CompanionTheory_RgEis_f_rep
-- name    : GlobalTheory.CompanionTheory.RgEis.f_rep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T11:57:15.416338+00:00
-- url     : https://prove2.me/theorems/f1e44667-3d4f-4dac-8715-17c8b92b9d1d
-- title:
--   Rg Eis: f rep
-- statement:
--   The Rg Eis construction uses the f rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StagedEstimateHolds.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StagedEstimateHolds.lean#L71-L74

import Mathlib
import Definitions.hex_89.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_StripEntire
import Definitions.hex_73.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StagedEstimateHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEis
open PositivityTheory.RgEis
variable {G : Type} [Group G] {P Δ Γ : Subgroup G}

theorem GlobalTheory.CompanionTheory.RgEis.f_rep {X : Type} {f : G → X} (hf : ∀ γ ∈ Γ, γ ∈ P → ∀ x, f (γ * x) = f x) (y : Γ) (g : G) :
    f (rep (cls y : Cos P Γ) * g) = f (y * g) := by sorry
