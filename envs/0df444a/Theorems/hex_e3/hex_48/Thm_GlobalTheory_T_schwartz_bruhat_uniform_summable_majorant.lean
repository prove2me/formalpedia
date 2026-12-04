-- Prove2me | Theorems.hex_e3.hex_48.Thm_GlobalTheory_T_schwartz_bruhat_uniform_summable_majorant
-- name    : GlobalTheory.T.schwartz_bruhat_uniform_summable_majorant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:41:32.877488+00:00
-- url     : https://prove2.me/theorems/e34825c0-a14f-5982-906b-e70540b1a77e
-- title:
--   T: schwartz bruhat uniform summable majorant
-- statement:
--   The T construction uses the schwartz bruhat uniform summable majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzBruhatUniformSummableMajorantStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzBruhatUniformSummableMajorantStatement.lean#L9-L11

import Mathlib
import Definitions.hex_8f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatUniformSummableMajorant
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_83.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatUniformSummableMajorantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.EisRk1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2 GroundTheory.Automorphic.GodementSection IdeleGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schwartz_bruhat_uniform_summable_majorant : ∀ {K : Type _} [Field K] [NumberField K], ∀ {F : (Fin 2 → 𝔸[K]) → ℂ} (hF : F ∈ schwartzBruhat2 K) {C : Set (GL (Fin 2) 𝔸[K])} (hC : IsCompact C), ∃ u : (Fin 2 → K) → ℝ, Summable u ∧ ∀ h ∈ C, ∀ ξ : Fin 2 → K,
      ‖F ((fun i ↦ algebraMap K 𝔸[K] (ξ i)) ᵥ* (h : Matrix (Fin 2) (Fin 2) 𝔸[K]))‖ ≤ u ξ := by sorry
