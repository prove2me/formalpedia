-- Prove2me | Theorems.hex_e5.hex_04.Thm_GlobalTheory_CompanionTheory_LieStable_conj_mem
-- name    : GlobalTheory.CompanionTheory.LieStable.conj_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:21:53.192222+00:00
-- url     : https://prove2.me/theorems/e5047a6e-6e0b-5594-82ab-3aa099b8894e
-- title:
--   Lie Stable: conj mem
-- statement:
--   The Lie Stable construction uses the conj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicStabilizerBlockUnit.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicStabilizerBlockUnit.lean#L25-L35

import Mathlib
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_5d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicStabilizerBlockUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LieStable
open scoped Matrix.Norms.Operator
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LieStable.conj_mem {G : Set (Matrix (Fin n) (Fin n) ℂ)} (hG : GlobalTheory.LinRed.IsLinRed G)
    {𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ G)
    {g Y : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ G) (hY : Y ∈ 𝔤) : g * Y * g⁻¹ ∈ 𝔤 := by sorry
