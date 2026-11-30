-- Prove2me | Theorems.hex_fc.hex_93.Thm_GlobalTheory_CohomologicalConjSelfDualTempered_UnrModel_kgl_eq_ko
-- name    : GlobalTheory.CohomologicalConjSelfDualTempered.UnrModel.kgl_eq_ko
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:45:22.408243+00:00
-- url     : https://prove2.me/theorems/fc93f4e0-14e1-52e3-a698-ab41e921948c
-- title:
--   Unr Model: kgl eq ko
-- statement:
--   The Unr Model construction uses the kgl eq ko property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsTemperedGLOfHasSatGL.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsTemperedGLOfHasSatGL.lean#L23-L24

import Mathlib
import Definitions.hex_45.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CohomologicalCsdTemperedUnrOfFull
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_66.hex_66.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsTemperedGLOfHasSatGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CohomologicalConjSelfDualTempered GlobalTheory.CohomologicalConjSelfDualTempered.UnrModel
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.CohomologicalConjSelfDualTempered.UnrModel.kgl_eq_ko (n : ℕ) : GlobalTheory.LFun.KGL w n = GlobalTheory.SplitWeil.KO (w.adicCompletion E) (Fin n) := by sorry
