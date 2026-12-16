-- Prove2me | Theorems.hex_ea.hex_5f.Thm_GlobalTheory_CompanionTheory_FJE_Wz_sh_nzx
-- name    : GlobalTheory.CompanionTheory.FJE.Wz_sh_nzx
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T22:26:55.276313+00:00
-- url     : https://prove2.me/theorems/ea5f0669-a418-5553-aaa4-8b0ac5773737
-- title:
--   FJE: Wz sh nzx
-- statement:
--   The FJE construction uses the Wz sh nzx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoefficientHeisenbergEquivariance.lean#L24-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoefficientHeisenbergEquivariance.lean#L24-L80

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_54.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftEisensteinLevelSubgroup
import Definitions.hex_d7.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumMeas
import Definitions.hex_dc.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCharacterPropertiesStatement
import Definitions.hex_54.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCharacterCommutatorStatement
import Definitions.hex_93.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionInvariantHeisenbergWeylStatement
import Definitions.hex_17.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentAdditiveLawStatement
import Definitions.hex_0c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftConjHeisenbergStatement
import Definitions.hex_73.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientHeisenbergEquivariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FJE

theorem GlobalTheory.CompanionTheory.FJE.Wz_sh_nzx : ∀ {D : D7} {n ρ p : ℕ} {hn : ρ + p = n} (M : Maps D hn) (m : Meas D ρ p)
    (ψ : AddChar (AF D.host.F) ℂ), IsCharAF D.host.F ψ → ∀ (b₀ : HermE D ρ) (χ : (AE D)ˣ →* Circle) (s : ℂ)
    (f : G D n → ℂ), IsLaw χ s f → ∀ (η : Mx D ρ p) (z : hermA D ρ) (x : Mx D ρ p) (h : G D n),
    Wz M m ψ b₀ f (M.sh η * (M.nzx z x * h)) =
      chz ψ b₀ z * GlobalTheory.CompanionTheory.FJE.chv ψ b₀ x η * Wz M m ψ b₀ f (M.sh η * h) := by sorry
