-- Prove2me | Theorems.hex_e9.hex_8d.Thm_Formalism_L2_finrank_eq_of_semilinear
-- name    : Formalism.L2.finrank_eq_of_semilinear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:10:48.447617+00:00
-- url     : https://prove2.me/theorems/e98d2cbb-b6fd-5411-ae91-721f28df5529
-- title:
--   L2: finrank eq of semilinear
-- statement:
--   The L2 construction uses the finrank eq of semilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverThm.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverThm.lean#L10-L25

import Definitions.hex_33.hex_93.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HeckeStdTwOfStd
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2

theorem Formalism.L2.finrank_eq_of_semilinear {K₁ K₂ M₁ M₂ : Type} [Field K₁] [Field K₂] [AddCommGroup M₁] [Module K₁ M₁]
    [AddCommGroup M₂] [Module K₂ M₂] (σ : K₁ ≃+* K₂) (f : M₁ →ₛₗ[σ.toRingHom] M₂) (P : Submodule K₂ M₂)
    (hinj : Function.Injective f) (hrange : ∀ y, y ∈ P ↔ ∃ z, f z = y) :
    finrank K₁ M₁ = finrank K₂ P := by sorry
