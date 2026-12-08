-- Prove2me | Theorems.hex_ee.hex_95.Thm_PositivityTheory_Rg_Rsw_L_LBumpEx_U_isCompact
-- name    : PositivityTheory.Rg.Rsw.L.LBumpEx.U_isCompact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:06:11.248498+00:00
-- url     : https://prove2.me/theorems/ee9509a0-b79f-5a61-8c34-72ca22a446b2
-- title:
--   LBump Ex: U is Compact
-- statement:
--   The LBump Ex construction uses the U is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/IntMatIsCompact.lean#L46-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/IntMatIsCompact.lean#L46-L74

import Definitions.hex_22.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LBumpExA
import Definitions.hex_19.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_IntMatIsCompact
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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LBumpEx
variable {D : D7}
open Classical

theorem PositivityTheory.Rg.Rsw.L.LBumpEx.U_isCompact {S : Finset (Pl D)} {ef : AfE D} (hef : ef ∈ intAE D)
    (hS : ∀ v : Pl D, cf v ef = if v ∈ S then 1 else 0) {N : ℕ} (hN : 0 < N) (m n : ℕ) :
    IsCompact (U S ef N m n : Set (Matrix (Fin m) (Fin n) (AfE D))) := by sorry
