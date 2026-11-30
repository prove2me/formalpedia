-- Prove2me | Theorems.hex_f7.hex_cd.Thm_P2M_GlobalTheory_Models_ModTh_abc_N__of_range_c7cb1fc5eecc
-- name    : P2M_GlobalTheory_Models_ModTh_abc_N__of_range_c7cb1fc5eecc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:32:48.966042+00:00
-- url     : https://prove2.me/theorems/f7cde6a5-7016-4a9a-abf4-978395f59563
-- title:
--   P2 M Global Theory Models Mod Th abc N  of range c7cb1fc5eecc: P2 M Global Theory Models Mod Th abc N  of range c7cb1fc5eecc
-- statement:
--   The P2 M Global Theory Models Mod Th abc N  of range c7cb1fc5eecc construction uses the P2 M Global Theory Models Mod Th abc N  of range c7cb1fc5eecc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HomToCharacterLineEqZero.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HomToCharacterLineEqZero.lean#L15-L23

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_64.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPushOfSurjective
import Definitions.hex_a8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPreimageOfInjectiveFinDimRepModelHomStatement
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelObjAndAbcStatement
import Definitions.hex_2f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicitySubquotientLatticeLeStatement
import Definitions.hex_b2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenWeightsCloseOfHeightGammaConditionsStatement
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleLetterDataWindowArithmeticStatement
import Definitions.hex_ab.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HomToCharacterLineEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.Models

theorem P2M_GlobalTheory_Models_ModTh_abc_N__of_range_c7cb1fc5eecc {k G : Type} [Field k] [Group G] {l n : ℕ} {R : RingPG k l} {F : DFun R n G}
    {r : ℕ} {Dt : TopData n r} (M : ModTh F Dt) (e : ℤ) (h1 : -1 ≤ e) (h2 : e < Dt.t) :
    ABC (F.D (chr (M.ω ^ (-e)))) Dt.w Dt.wst (M.Nχ e) := by sorry

alias «GlobalTheory».«Models».«ModTh».«abc_Nχ_of_range» := P2M_GlobalTheory_Models_ModTh_abc_N__of_range_c7cb1fc5eecc
