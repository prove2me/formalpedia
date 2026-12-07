-- Prove2me | Theorems.hex_e5.hex_9f.Thm_GlobalTheory_CompanionTheory_WhNe_mul_mem_ball_iff
-- name    : GlobalTheory.CompanionTheory.WhNe.mul_mem_ball_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:56.230151+00:00
-- url     : https://prove2.me/theorems/e59f1c55-5be8-5dab-af98-59f3eba8fe87
-- title:
--   Wh Ne: mul mem ball iff
-- statement:
--   The Wh Ne construction uses the mul mem ball iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNonvanishing.lean#L69-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNonvanishing.lean#L69-L78

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_4c.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhNe
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.WhNe.mul_mem_ball_iff {n : ℕ} {h : Fˣ} (hh : h ∈ unitFiltrationUnits F n) (x : F) :
    (h : F) * x ∈ (valBall F 0 : Set F) ↔ x ∈ (valBall F 0 : Set F) := by sorry
