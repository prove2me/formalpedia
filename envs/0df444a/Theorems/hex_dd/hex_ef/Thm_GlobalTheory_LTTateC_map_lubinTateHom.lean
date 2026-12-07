-- Prove2me | Theorems.hex_dd.hex_ef.Thm_GlobalTheory_LTTateC_map_lubinTateHom
-- name    : GlobalTheory.LTTateC.map_lubinTateHom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:50:53.476784+00:00
-- url     : https://prove2.me/theorems/ddef813b-7e1a-53bc-81bb-9f2e203d1c83
-- title:
--   LTTate C: map lubin Tate Hom
-- statement:
--   The LTTate C construction uses the map lubin Tate Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfHasSumZero.lean#L95-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfHasSumZero.lean#L95-L108

import Mathlib
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ExistsNotInduces
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfHasSumZero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTTateC
open GroundTheory.LocalField.FormalGroup
variable {A B : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Finite (IsLocalRing.ResidueField B)]

theorem GlobalTheory.LTTateC.map_lubinTateHom (e : A ≃+* B) {π : A} (hπ : Irreducible π) {f : PowerSeries A}
    (hf : IsLubinTateSeries π f) {π' : B} (hπ' : Irreducible π') {f' : PowerSeries B}
    (hf' : IsLubinTateSeries π' f') (hff : PowerSeries.map (e : A →+* B) f = f') (a : A) :
    PowerSeries.map (e : A →+* B) (lubinTateHom hπ hf hf a).toPowerSeries =
      (lubinTateHom hπ' hf' hf' (e a)).toPowerSeries := by sorry
