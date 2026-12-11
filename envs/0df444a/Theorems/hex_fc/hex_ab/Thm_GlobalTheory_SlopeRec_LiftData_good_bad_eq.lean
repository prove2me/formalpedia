-- Prove2me | Theorems.hex_fc.hex_ab.Thm_GlobalTheory_SlopeRec_LiftData_good_bad_eq
-- name    : GlobalTheory.SlopeRec.LiftData.good_bad_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T12:00:23.78264+00:00
-- url     : https://prove2.me/theorems/fcab0d25-302d-5ad1-a665-fd93a317cc1c
-- title:
--   Lift Data: good bad eq
-- statement:
--   The Lift Data construction uses the good bad eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsIsDeepOfField.lean#L219-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsIsDeepOfField.lean#L219-L232

import Mathlib
import Definitions.hex_da.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FacWithCsNonneg
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharsPrime
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_b3.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsIsDeepOfField
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SlopeRec
open NumberField Finset Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants Formalism.HN
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
open Formalism.L2.Pj hiding kap
open GlobalTheory.CompHt hiding rhoB
open GlobalTheory.LevDesc GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (Q : ParamsT D L P)
open GlobalTheory.SlopeRec.LiftData
variable {T : CoreJ D} {i : Fin D.R.m} (Y : LiftData T i)
variable (h : T.Q.Pins) (hK : KeepsCusp Y.U (gKap T.Q ((i : ℕ) + 1))) (he : IsIdempotentElem (goodIdemTw Y.om i))
include h hK he

theorem GlobalTheory.SlopeRec.LiftData.good_bad_eq :
    Y.NN ⊓ (LinearMap.range Y.eGood).restrictScalars (𝓞 Y.c.F) = latGood Y.typeLevel Y.fr Y.U _ Y.ψ Y.om i ∧
      Y.NN ⊓ (LinearMap.ker Y.eGood).restrictScalars (𝓞 Y.c.F) = latBad Y.typeLevel Y.fr Y.U _ Y.ψ Y.om i := by sorry
