-- Prove2me | Theorems.hex_e3.hex_dc.Thm_PositivityTheory_ThKG_Loc_unramifiedDeterminedBySpherical_holds
-- name    : PositivityTheory.ThKG.Loc.unramifiedDeterminedBySpherical_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:30:34.69501+00:00
-- url     : https://prove2.me/theorems/e3dc1cb4-0457-5694-b9de-ada8a0486022
-- title:
--   Loc: unramified Determined By Spherical holds
-- statement:
--   The Loc construction uses the unramified Determined By Spherical holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/UnramifiedDeterminedBySphericalHolds.lean#L157-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/UnramifiedDeterminedBySphericalHolds.lean#L157-L160

import Definitions.hex_3c.hex_76.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedMultiplicityOneProportional
import Definitions.hex_0c.hex_83.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_MemLatWIff
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_7a.hex_2c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Vaceigen
import Definitions.hex_b3.hex_c4.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_UnramifiedDeterminedBySphericalHolds
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKH.Iwas PositivityTheory.ThKG.Tow.Levi
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁} {i₀ i₁ r s : ℕ} {v : Pl F}

theorem PositivityTheory.ThKG.Loc.unramifiedDeterminedBySpherical_holds : UnramifiedDeterminedBySpherical := by sorry
