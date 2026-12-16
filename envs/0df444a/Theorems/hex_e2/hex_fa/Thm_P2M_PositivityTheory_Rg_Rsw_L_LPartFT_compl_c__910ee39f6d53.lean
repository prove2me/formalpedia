-- Prove2me | Theorems.hex_e2.hex_fa.Thm_P2M_PositivityTheory_Rg_Rsw_L_LPartFT_compl_c__910ee39f6d53
-- name    : P2M_PositivityTheory_Rg_Rsw_L_LPartFT_compl_c__910ee39f6d53
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T17:04:54.067251+00:00
-- url     : https://prove2.me/theorems/e2fa352e-0fa7-5f50-996e-89e6472cdf11
-- title:
--   P2 M Positivity Theory Rg Rsw L LPart FT compl c  910ee39f6d53: P2 M Positivity Theory Rg Rsw L LPart FT compl c  910ee39f6d53
-- statement:
--   The P2 M Positivity Theory Rg Rsw L LPart FT compl c  910ee39f6d53 construction uses the P2 M Positivity Theory Rg Rsw L LPart FT compl c  910ee39f6d53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ThetaCoefficients/LPartFTD.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ThetaCoefficients/LPartFTD.lean#L46-L50

import Definitions.hex_03.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LPartFTC
import Definitions.hex_4c.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullbackSchwartzLinearIndependentStatement
import Definitions.hex_be.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LPartFTD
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
open PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisCovar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LPartFT
variable {D : D7} {n r t a : ℕ}

theorem P2M_PositivityTheory_Rg_Rsw_L_LPartFT_compl_c__910ee39f6d53 (hn : r + t = n) : IsCompl (c₁ D hn) 1 := by sorry

alias «PositivityTheory».«Rg».«Rsw».«L».«LPartFT».«compl_c₁» := P2M_PositivityTheory_Rg_Rsw_L_LPartFT_compl_c__910ee39f6d53
