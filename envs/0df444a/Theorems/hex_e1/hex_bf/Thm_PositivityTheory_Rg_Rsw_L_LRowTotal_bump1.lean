-- Prove2me | Theorems.hex_e1.hex_bf.Thm_PositivityTheory_Rg_Rsw_L_LRowTotal_bump1
-- name    : PositivityTheory.Rg.Rsw.L.LRowTotal.bump1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:02:33.711854+00:00
-- url     : https://prove2.me/theorems/e1bf30e8-19f0-58a9-b0aa-0ff2d7253745
-- title:
--   LRow Total: bump1
-- statement:
--   The LRow Total construction uses the bump1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LRowTotal.lean#L39-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LRowTotal.lean#L39-L92

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_3e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IkedaPartialFourierIntegralMemAdelicSchwartz
import Definitions.hex_6e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNonnegativeSchwartzBump
import Definitions.hex_2b.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LRowTotal
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LRowTotal
open GlobalTheory.RegSch.IkSchwartz (AEf)

theorem PositivityTheory.Rg.Rsw.L.LRowTotal.bump1 {D : D7} {θ : InfFam D} (hθ : IsInfFam θ) (p : ℕ) (y₁ : Mx D 1 p) {N : Set (Mx D 1 p)}
    (hN : N ∈ 𝓝 y₁) : ∃ η ∈ schwartzA θ 1 p, Continuous η ∧ HasCompactSupport η ∧
      (∀ y, 0 ≤ (η y).re ∧ (η y).im = 0) ∧ (∀ y, y ∉ N → η y = 0) ∧ 0 < (η y₁).re := by sorry
