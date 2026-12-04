-- Prove2me | Theorems.hex_f6.hex_81.Thm_GlobalTheory_CutStdLat_latO_iff_of_St
-- name    : GlobalTheory.CutStdLat.latO_iff_of_St
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:01:39.412011+00:00
-- url     : https://prove2.me/theorems/f681f2b3-4eac-5e67-8128-49996969639c
-- title:
--   Cut Std Lat: lat O iff of St
-- statement:
--   The Cut Std Lat construction uses the lat O iff of St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatOIffOfSt.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatOIffOfSt.lean#L22-L30

import Mathlib
import Definitions.hex_cd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumProdPartialEqZero
import Definitions.hex_ec.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentTwistedGroupEndomorphism
import Definitions.hex_30.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeStabilizerOfLocalIntegralInBasis
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_bf.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentSumAddConjComponentIndicatorStatement
import Definitions.hex_d8.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentCutMemLatticeStabilizerOfProductLevelStatement
import Definitions.hex_39.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatOIffOfSt
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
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
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
noncomputable section
open GlobalTheory GlobalTheory.CutStdLat
open GlobalTheory.FunObj Matrix

theorem GlobalTheory.CutStdLat.latO_iff_of_St {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
    (S : GridChoice W U) {t : T} (j : ℕ) (βS : GL (Fin (G.V (.top j)).rank) (Lev.EAf D))
    (βT : GL (Fin (G.V (.top (j + 1))).rank) (Lev.EAf D)) (hβS : IsFrame βS (colLat (S.N.fr (.top j))))
    (hβT : IsFrame βT (colLat (S.N.fr (.top (j + 1))))) (g : GA D (G.V (.top (j + 1))))
    (hT : Lev.finE (G.V (.top (j + 1))) g ∈ St βT) (x : WO (G.pS (.top t j : Pair T)) (G.pT (.top t j : Pair T))) :
    x ∈ stdLatO S (.top t j) ↔ actO _ _ 1 g x ∈ stdLatO S (.top t j) := by sorry
