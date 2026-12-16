-- Prove2me | Theorems.hex_ed.hex_84.Thm_GlobalTheory_LastVertexLoc_inBasis_grid_cast
-- name    : GlobalTheory.LastVertexLoc.inBasis_grid_cast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:37:28.417998+00:00
-- url     : https://prove2.me/theorems/ed843ef9-bf27-5073-8f1f-f185b2a6567c
-- title:
--   Last Vertex Loc: in Basis grid cast
-- statement:
--   The Last Vertex Loc construction uses the in Basis grid cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExpansionSumProdLastVertexMovedEq.lean#L385-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExpansionSumProdLastVertexMovedEq.lean#L385-L389

import Mathlib
import Definitions.hex_59.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowShiftEq
import Definitions.hex_94.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedLocalTotalTensorFixedByInnerVertexLevel
import Definitions.hex_a4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActOChiRight
import Definitions.hex_6a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridStandardVacuumScalarEqProdLocalPlaces
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatHatStabOfHatL
import Definitions.hex_d1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColPtInvMemStdLatIff
import Definitions.hex_6f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GivenLevelInner
import Definitions.hex_c9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopPairSourceCharProdLocalIdeles
import Definitions.hex_92.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitaryConjAtPlaceEqDetLatticeBasisComponent
import Definitions.hex_cb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionSchrodingerModelFiniteIdempotent
import Definitions.hex_57.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsThetaAtOfVac
import Definitions.hex_91.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExpansionSumProdLastVertexMovedEq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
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
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.LastVertexInv GlobalTheory.LastVertexMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.LastVertexLoc
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Matrix ValuativeRel GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StdFrames GlobalTheory.RowVacScalar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}

theorem GlobalTheory.LastVertexLoc.inBasis_grid_cast (S : GridChoice W U) (w : Pl D.host.E) (n : ℕ) (e : D.R.m = n) (g : FinPt G (.grid D.R.m D.R.m)) {a : ℕ}
    (h : a = (G.V (.grid n D.R.m)).rank) (h' : a = (G.V (.grid D.R.m D.R.m)).rank) :
    inBasis h (S.B.β n D.R.m) w (finG (G.V (.grid n D.R.m)) (e ▸ g : FinPt G (.grid n D.R.m))) =
      inBasis h' (S.B.β D.R.m D.R.m) w (finG (G.V (.grid D.R.m D.R.m)) g) := by sorry
