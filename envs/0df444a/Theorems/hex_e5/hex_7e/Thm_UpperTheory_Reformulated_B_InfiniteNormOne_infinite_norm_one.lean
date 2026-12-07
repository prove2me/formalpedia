-- Prove2me | Theorems.hex_e5.hex_7e.Thm_UpperTheory_Reformulated_B_InfiniteNormOne_infinite_norm_one
-- name    : UpperTheory.Reformulated.B.InfiniteNormOne.infinite_norm_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:29:47.35007+00:00
-- url     : https://prove2.me/theorems/e57e22fd-459e-5715-b93b-b810ba4d75a3
-- title:
--   Infinite Norm One: infinite norm one
-- statement:
--   The Infinite Norm One construction uses the infinite norm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/InfiniteNormOne.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/InfiniteNormOne.lean#L8-L30

import Mathlib
import Definitions.hex_bc.hex_88.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutDef
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AbsoluteValueAltAlt
import Definitions.hex_5a.hex_8c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteNormOne
import Theorems.hex_d8.hex_9b.Thm_GlobalTheory_RatAut_infinite_norm_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.InfiniteNormOne.infinite_norm_one :
    ∀ {F E : Type} [inst : Field F] [inst_1 : NumberField F] [inst_2 : Field E] [inst_3 : NumberField E]
      [inst_4 : Algebra F E] {σ : E →ₐ[F] E} {B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E}
      {JT : Matrix (Fin nT) (Fin nT) E} {ξ₀ : E}
      {θ : NumberField.InfinitePlace F → TensorProduct F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf F) E →+* ℂ}
      {ι : (NumberField.InfinitePlace F → ℂ) →+ Formalism.IndefR.DatumF.AEF F E},
      PositivityTheory.ThKW.Ctx σ B JS JT ξ₀ θ ι → {t : E | t * (σ : E → E) t = (1 : E)}.Infinite := by sorry
