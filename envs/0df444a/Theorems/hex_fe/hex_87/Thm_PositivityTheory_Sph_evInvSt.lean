-- Prove2me | Theorems.hex_fe.hex_87.Thm_PositivityTheory_Sph_evInvSt
-- name    : PositivityTheory.Sph.evInvSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:01:06.033489+00:00
-- url     : https://prove2.me/theorems/fe873330-6f10-5d86-80ad-7bcf21508f2b
-- title:
--   Sph: ev Inv St
-- statement:
--   The Sph construction uses the ev Inv St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunEvInv.lean#L39-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunEvInv.lean#L39-L56

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_81.hex_98.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTriple
import Definitions.hex_5d.hex_63.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LinearAct
import Definitions.hex_ea.hex_9e.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locpair
import Definitions.hex_ba.hex_c9.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunEvInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
open Formalism.UG (IsInertAt)
open GlobalTheory.LFun.InertChart (under_eq_iff)
open EvInv

theorem PositivityTheory.Sph.evInvSt : EvInvSt := by sorry
