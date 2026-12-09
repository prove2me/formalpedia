-- Prove2me | Theorems.hex_ea.hex_fa.Thm_PositivityTheory_Sph_Tr_closeSph
-- name    : PositivityTheory.Sph.Tr.closeSph
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T03:24:59.529894+00:00
-- url     : https://prove2.me/theorems/eafa4733-5e5f-571d-8b48-821a754e89ac
-- title:
--   Tr: close Sph
-- statement:
--   The Tr construction uses the close Sph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/SphericalClosure/CloseSph.lean#L28-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/SphericalClosure/CloseSph.lean#L28-L193

import Definitions.hex_03.hex_5f.Def_Development_WeilBound_ThetaLifts_AgreeOfLeaves
import Definitions.hex_b9.hex_bb.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaEvaluationZeroCone
import Definitions.hex_4e.hex_9f.Def_Development_WeilBound_ThetaLifts_WeilDomination_ExistsUnitChrWNe
import Definitions.hex_62.hex_2e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_InjPure
import Mathlib
import Definitions.hex_bb.hex_2b.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCountFinal
import Definitions.hex_19.hex_68.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtInt
import Definitions.hex_48.hex_47.Def_Development_WeilBound_ThetaLifts_WeilDomination_SwAnisoXOf
import Definitions.hex_6c.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BadFin
import Definitions.hex_2e.hex_62.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoCoinvariantsOfBernstein
import Definitions.hex_f0.hex_b4.Def_Development_WeilBound_ThetaLifts_SmallCones_SplitInv
import Definitions.hex_11.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_HypOf
import Definitions.hex_56.hex_7a.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_FLocBOf
import Definitions.hex_b9.hex_f7.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_BumpAFin
import Definitions.hex_b6.hex_47.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_DarbouxExt
import Definitions.hex_b3.hex_c4.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_UnramifiedDeterminedBySphericalHolds
import Definitions.hex_a9.hex_6b.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_RamifiedMultiplicityOneOfBernstein
import Definitions.hex_82.hex_e9.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ArchimedeanMultiplicityOneOfLie
import Definitions.hex_89.hex_a4.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_ExistsVol
import Definitions.hex_a2.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_LocAOf
import Definitions.hex_87.hex_d6.Def_Development_WeilBound_ThetaLifts_LocalTheory_LocBOf
import Definitions.hex_09.hex_80.Def_Development_WeilBound_ThetaLifts_Reductions_TopPolarZero_PolZero
import Definitions.hex_38.hex_5e.Def_Development_WeilBound_ThetaLifts_Reductions_JoinTriOf
import Definitions.hex_4e.hex_7d.Def_Development_WeilBound_ThetaLifts_SphericalLattices_SphericalClosure_EndCore
import Definitions.hex_ea.hex_be.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ThetaKillsCuspFormsSpherical
import Definitions.hex_11.hex_d9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HoweMaximalTori_MaxFinTOfPublished
import Definitions.hex_3c.hex_93.Def_Development_WeilBound_ThetaLifts_SphericalLattices_SphericalClosure_CloseSph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem PositivityTheory.Sph.Tr.closeSph
    (hKCo : PositivityTheory.KCo.DictSt → GlobalTheory.ThK.KCoinv)
    (hSo : GlobalTheory.ThK.KFin → PositivityTheory.ThKF.SoCoinv)
    (hH1Ram : PositivityTheory.ThKG.Loc.RamifiedMultiplicityOne)
    (hFinRam : PositivityTheory.ThK.FinRam)
    (hFinSplit : PositivityTheory.ThK.FinSplit)
    (hSph : PositivityTheory.Sph.SphTri)
    (hFinInert : PositivityTheory.ThK.FinInert)
    (h_GlobalTheory_RealLift_LieSecond : GlobalTheory.RealLift.LieSecond)
    (h_Weil6_ThKF_ArchLie : PositivityTheory.ThKF.ArchLie)
    (h_GlobalTheory_ThK_KReal : GlobalTheory.ThK.KReal)
    (hSiegelSet : GlobalTheory.Published.SiegelSetUnitary)
    (h_GlobalTheory_ThK_Dbl_EisBL : GlobalTheory.ThK.Dbl.EisBL)
    (h_GlobalTheory_ThK_Dbl_SiegelWeilStd : GlobalTheory.ThK.Dbl.SiegelWeilStd)
    (h_Weil6_ThKG_Tow_WeilEx : PositivityTheory.ThKG.Tow.WeilEx) :
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ThetaIntegralsAgree ∧ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.LocalMatching := by sorry
