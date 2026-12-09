-- Prove2me | Theorems.hex_f1.hex_31.Thm_PositivityTheory_Rg_Rsw_L_LIkSch_isCompact_K
-- name    : PositivityTheory.Rg.Rsw.L.LIkSch.isCompact_K
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T03:19:04.166704+00:00
-- url     : https://prove2.me/theorems/f1316abb-68ee-5583-a0f1-210b120127e5
-- title:
--   LIk Sch: is Compact K
-- statement:
--   The LIk Sch construction uses the is Compact K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LIkSch.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LIkSch.lean#L22-L25

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_b7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompactAverageSchwartzProjectionMemAdelicSchwartStatement
import Definitions.hex_84.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IkedaPartialFourierIntegralMemAdelicSchwartzStatement
import Definitions.hex_9b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GoodMajorantLevelConjUnitaryAdelicMaximalCompactStatement
import Definitions.hex_b6.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDecompositionWittIsotropicStabilizeStatement
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
import Definitions.hex_f5.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LIkSch
import Theorems.hex_6d.hex_95.Thm_GlobalTheory_RegSch_Lvl_Good_isCompact_K
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LIkSch

theorem PositivityTheory.Rg.Rsw.L.LIkSch.isCompact_K {D : D7} {T T₀ : HSp D} {r : ℕ} (d : HypDec T T₀ r) {l : Lvl T} (hl : l.Good) :
    IsCompact (l.K : Set (GA D T)) := by sorry
