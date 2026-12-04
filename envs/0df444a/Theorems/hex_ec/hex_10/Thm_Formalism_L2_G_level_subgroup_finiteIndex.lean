-- Prove2me | Theorems.hex_ec.hex_10.Thm_Formalism_L2_G_level_subgroup_finiteIndex
-- name    : Formalism.L2.G.level_subgroup_finiteIndex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:52.169192+00:00
-- url     : https://prove2.me/theorems/ec109eae-c289-56bb-9a4a-a5d5e266a5c1
-- title:
--   G: level subgroup finite Index
-- statement:
--   The G construction uses the level subgroup finite Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/LevFinIdxPI.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/LevFinIdxPI.lean#L22-L32

import Definitions.hex_27.hex_03.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LevelProdIdx
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_1f.hex_d8.Def_Formalism_PeriodIntegrals_LevelProdIdx
import Definitions.hex_00.hex_1c.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevFinIdxPI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.G.level_subgroup_finiteIndex (hc : Formalism.BasicNotions.CMData F E) (S : Formalism.BasicNotions.HSpace E)
    (Lb : Submodule (𝓞 E) (Fin S.rank → E))
    (Uloc : ∀ v : HeightOneSpectrum (𝓞 F), Subgroup (GL (Fin S.rank) (E ⊗[F] v.adicCompletion F)))
    (U : Subgroup (GL (Fin S.rank) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)))
    (hfin : Module.Finite (𝓞 E) Lb) (hspan : Submodule.span E (Lb : Set (Fin S.rank → E)) = ⊤)
    (hU : ∀ x, x ∈ U ↔ x ∈ UPts hc.sig S.gram (FiniteAdeleRing (𝓞 F) F) ∧ ∀ v, bc (prV (E := E) v) x ∈ Uloc v)
    (hlev : ∀ v, Uloc v ≤ levelVL hc.sig S.gram v Lb)
    (hcof : {v | Uloc v ≠ levelVL hc.sig S.gram v Lb}.Finite)
    (hidx : ∀ v, (Uloc v).relIndex (levelVL hc.sig S.gram v Lb) ≠ 0) :
    Formalism.L2.G.LevFinIdx hc S Lb U := by sorry
