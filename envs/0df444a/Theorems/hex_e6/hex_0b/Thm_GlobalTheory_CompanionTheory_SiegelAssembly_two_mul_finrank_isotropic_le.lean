-- Prove2me | Theorems.hex_e6.hex_0b.Thm_GlobalTheory_CompanionTheory_SiegelAssembly_two_mul_finrank_isotropic_le
-- name    : GlobalTheory.CompanionTheory.SiegelAssembly.two_mul_finrank_isotropic_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:15:43.738257+00:00
-- url     : https://prove2.me/theorems/e60be457-515c-572b-bfb5-7a271f6fd822
-- title:
--   Siegel Assembly: two mul finrank isotropic le
-- statement:
--   The Siegel Assembly construction uses the two mul finrank isotropic le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsThetaIntLtTopOfEqZero.lean#L15-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsThetaIntLtTopOfEqZero.lean#L15-L35

import Mathlib
import Definitions.hex_95.hex_3f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_ThetaOrbits
import Definitions.hex_ed.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsThetaIntLtTopOfEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelAssembly

theorem GlobalTheory.CompanionTheory.SiegelAssembly.two_mul_finrank_isotropic_le {E : Type} [Field E] [NumberField E] [StarRing E] (B : HSpace E)
    (W : Submodule E B.V) (hW : ∀ x ∈ W, ∀ y ∈ W, B.hT x y = 0) : 2 * Module.finrank E W ≤ B.rank := by sorry
