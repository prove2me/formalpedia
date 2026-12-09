-- Prove2me | Theorems.hex_e1.hex_4b.Thm_GlobalTheory_CompanionTheory_FJE_integral_chv_rt_eq_zero
-- name    : GlobalTheory.CompanionTheory.FJE.integral_chv_rt_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T07:02:57.858242+00:00
-- url     : https://prove2.me/theorems/e14b7a9f-5606-56da-a63e-cfece1c92589
-- title:
--   FJE: integral chv rt eq zero
-- statement:
--   The FJE construction uses the integral chv rt eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeisenbergCharacterIntegralVanishes.lean#L65-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeisenbergCharacterIntegralVanishes.lean#L65-L80

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_54.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftEisensteinLevelSubgroup
import Definitions.hex_d7.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumMeas
import Definitions.hex_a4.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeisenbergCharacterBilinearLawsStatement
import Definitions.hex_99.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeisenbergCharacterIntegralVanishes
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FJE
variable {D : D7} {ρ p : ℕ}
open scoped Pointwise

theorem GlobalTheory.CompanionTheory.FJE.integral_chv_rt_eq_zero {D : D7} {ρ p : ℕ} (m : Meas D ρ p) (ψ : AddChar (AF D.host.F) ℂ)
    (hψ : IsCharAF D.host.F ψ) (b₀ : HermE D ρ) (hdet : b₀.1.det ≠ 0)
    (ζ : Matrix (Fin ρ) (Fin p) D.host.E) (hζ : ζ ≠ 0) :
    ∫ x in m.𝓕, chv ψ b₀ x (rt ζ) ∂m.μ = 0 := by sorry
