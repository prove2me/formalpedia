-- Prove2me | Theorems.hex_fa.hex_5f.Thm_GlobalTheory_Poinc_PreModel_isClassSum_lim
-- name    : GlobalTheory.Poinc.PreModel.isClassSum_lim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:10:09.552549+00:00
-- url     : https://prove2.me/theorems/fa5f64d8-fe97-5008-835e-85ba38fff2ff
-- title:
--   Pre Model: is Class Sum lim
-- statement:
--   The Pre Model construction uses the is Class Sum lim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsUnitTermZero.lean#L122-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsUnitTermZero.lean#L122-L124

import Mathlib
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_0e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateNontrivial
import Definitions.hex_0c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxOrbitSumsOfGaloisClassSums
import Definitions.hex_50.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsUnitTermZero
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing GlobalTheory.PolFan GlobalTheory.LocM
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.PreModel
open TateSys
variable {O : Type} [CommRing O] {bar : O → O} {q s : ℕ} {W : Matrix (Fin s) (Fin s) ℤ} {A : Type} [CommRing A] [IsLocalRing A]
  (Φ : VPre bar q W A)

theorem GlobalTheory.Poinc.PreModel.isClassSum_lim (y : Φ.Y) (N : ℕ) (κ : Fin s → Φ.X y) (c : Φ.Q) :
    Φ.IsClassSum y N κ c (RingHom.id _) (lim Φ y (fun mu => ∀ v, CongMod N (mu v) (κ v)) c) := by sorry
