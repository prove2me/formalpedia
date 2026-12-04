-- Prove2me | Theorems.hex_dd.hex_08.Thm_GlobalTheory_CompanionTheory_WaveCp_Rep_isRep_limit
-- name    : GlobalTheory.CompanionTheory.WaveCp.Rep.isRep_limit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:56:19.589967+00:00
-- url     : https://prove2.me/theorems/dd08fdf0-806d-5661-b5c2-618b16f3af9f
-- title:
--   Rep: is Rep limit
-- statement:
--   The Rep construction uses the is Rep limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeSqrtMulSum.lean#L120-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeSqrtMulSum.lean#L120-L130

import Mathlib
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerToL
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
import Definitions.hex_a3.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LTLTInv
import Definitions.hex_1f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsRepUnique
import Definitions.hex_b2.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLpTwoOfCpt
import Definitions.hex_86.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeSqrtMulSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [MeasurableSpace (G n)] {μ : Measure (G n)}

theorem GlobalTheory.CompanionTheory.WaveCp.Rep.isRep_limit {Y : ℕ → Lp V 2 μ} {Y' : Lp V 2 μ} {h : ℕ → Mat n → V} {h' : Mat n → V}
    (hY : Filter.Tendsto Y Filter.atTop (nhds Y')) (hr : ∀ j, IsRep μ (h j) (Y j))
    (hp : ∀ x ∈ GLs n, Filter.Tendsto (fun j => h j x) Filter.atTop (nhds (h' x))) : IsRep μ h' Y' := by sorry
