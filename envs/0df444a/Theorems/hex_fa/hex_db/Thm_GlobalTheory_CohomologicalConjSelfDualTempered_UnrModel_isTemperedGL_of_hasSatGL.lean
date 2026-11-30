-- Prove2me | Theorems.hex_fa.hex_db.Thm_GlobalTheory_CohomologicalConjSelfDualTempered_UnrModel_isTemperedGL_of_hasSatGL
-- name    : GlobalTheory.CohomologicalConjSelfDualTempered.UnrModel.isTemperedGL_of_hasSatGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:45:55.026333+00:00
-- url     : https://prove2.me/theorems/fadbff3b-48f2-54e8-a2ab-c9bd67345f12
-- title:
--   Unr Model: is Tempered GL of has Sat GL
-- statement:
--   The Unr Model construction uses the is Tempered GL of has Sat GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsTemperedGLOfHasSatGL.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsTemperedGLOfHasSatGL.lean#L34-L38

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

theorem GlobalTheory.CohomologicalConjSelfDualTempered.UnrModel.isTemperedGL_of_hasSatGL (hT : GlobalTheory.CohomologicalConjSelfDualTempered.CohomologicalCsdTemperedUnr) (L : Type) [Field L] [NumberField L]
    [IsCMField L] (n : ℕ) (hn : 2 ≤ n) (π : CuspSub L n) (hc : π.IsCsd) (hcoh : GlobalTheory.GKCoh.IsCohomological π)
    (y : HeightOneSpectrum (𝓞 L)) (σ : SmIrr (GL (Fin n) (y.adicCompletion L))) (hσ : π.IsLocComp y σ)
    {B : Multiset ℂˣ} (hB : GlobalTheory.LFun.HasSatGL y σ.ρ B) : GlobalTheory.LocGL.IsTemperedGL σ.ρ := by sorry
