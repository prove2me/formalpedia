-- Prove2me | Theorems.hex_ed.hex_e2.Thm_P2M_GlobalTheory_FlatPlace_NormalJac_pr_mul__707b1a1093df
-- name    : P2M_GlobalTheory_FlatPlace_NormalJac_pr_mul__707b1a1093df
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:14:52.122286+00:00
-- url     : https://prove2.me/theorems/ede2c7a9-5789-53d7-abf9-e3fb207842a1
-- title:
--   P2 M Global Theory Flat Place Normal Jac pr mul  707b1a1093df: P2 M Global Theory Flat Place Normal Jac pr mul  707b1a1093df
-- statement:
--   The P2 M Global Theory Flat Place Normal Jac pr mul  707b1a1093df construction uses the P2 M Global Theory Flat Place Normal Jac pr mul  707b1a1093df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiFrameOfGridLatticeLargeDepth.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiFrameOfGridLatticeLargeDepth.lean#L35-L36

import Mathlib
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_a8.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsVEqOne
import Definitions.hex_58.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiFrameOfGridLatticeLargeDepth
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.FlatPlace GlobalTheory.LocMod GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.FlatPlace
open GlobalTheory.FlatPlace.NormalJac

theorem P2M_GlobalTheory_FlatPlace_NormalJac_pr_mul__707b1a1093df {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
    (x y : D.host.E) : p.pr (x * y) = p.pr x * p.pr y := by sorry

alias «GlobalTheory».«FlatPlace».«NormalJac».«pr_mul'» := P2M_GlobalTheory_FlatPlace_NormalJac_pr_mul__707b1a1093df
