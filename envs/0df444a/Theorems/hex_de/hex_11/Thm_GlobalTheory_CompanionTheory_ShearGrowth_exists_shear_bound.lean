-- Prove2me | Theorems.hex_de.hex_11.Thm_GlobalTheory_CompanionTheory_ShearGrowth_exists_shear_bound
-- name    : GlobalTheory.CompanionTheory.ShearGrowth.exists_shear_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:39:41.629703+00:00
-- url     : https://prove2.me/theorems/de11292f-7c2b-5c6f-b08e-b8e96ed730fc
-- title:
--   Shear Growth: exists shear bound
-- statement:
--   The Shear Growth construction uses the exists shear bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzHeightMajorantIntegrable.lean#L257-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzHeightMajorantIntegrable.lean#L257-L351

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOfMem
import Definitions.hex_04.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperateMultiplierPreservesSchwartz
import Definitions.hex_05.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShAdd
import Definitions.hex_2d.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightRightTranslateCompactBound
import Definitions.hex_46.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacobiMapsExist
import Definitions.hex_96.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousStandardUnitaryChartAndSymm
import Definitions.hex_aa.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzHeightMajorantIntegrable
import Theorems.hex_39.hex_3d.Thm_GlobalTheory_CompanionTheory_FourierN_mat_injective
import Theorems.hex_12.hex_0b.Thm_GlobalTheory_CompanionTheory_PcB_blockMatrix_multiply
import Theorems.hex_b0.hex_f0.Thm_GlobalTheory_CompanionTheory_PcB_block_diagonal_mul
import Theorems.hex_79.hex_29.Thm_GlobalTheory_SatakeWeyl_mat_injective
import Theorems.hex_e4.hex_09.Thm_GlobalTheory_VolPairExists_mat_injective
import Theorems.hex_f1.hex_ca.Thm_P2M_GlobalTheory_CompanionTheory_PcB_mat_mul__6cc775ba4caf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ShearGrowth
open GlobalTheory.CompanionTheory.PcB (blockMatrix_multiply block_diagonal_mul mat_mul')
open GlobalTheory.CompanionTheory.FourierN (mat_injective)

theorem GlobalTheory.CompanionTheory.ShearGrowth.exists_shear_bound (D : D7) (n ρ p : ℕ) (hn : ρ + p = n) (M : Maps D hn) (θ : InfFam D) (hθ : IsInfFam θ)
    (H : G D n → ℝ≥0) (hH : IsHt H) (hC : ∃ C : Set (G D n), IsCompact C ∧ ∀ g, ∃ q ∈ P D n, ∃ c ∈ C, g = q * c)
    (Φ : Mx D ρ p → ℂ) (hΦ : Φ ∈ schwartzA θ ρ p) :
    ∃ (A : ℝ) (N : ℕ), 0 < A ∧ ∀ (x : G D n) (y : Mx D ρ p), Φ y ≠ 0 →
      (H (x * M.sh y) : ℝ) ≤ A * rr (fun τ i j => compAt θ τ y i j) ^ N * (H x : ℝ) := by sorry
