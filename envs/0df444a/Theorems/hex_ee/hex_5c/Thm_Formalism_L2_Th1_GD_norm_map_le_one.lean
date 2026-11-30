-- Prove2me | Theorems.hex_ee.hex_5c.Thm_Formalism_L2_Th1_GD_norm_map_le_one
-- name    : Formalism.L2.Th1.GD.norm_map_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:34:12.838829+00:00
-- url     : https://prove2.me/theorems/ee5c2f5a-e705-4584-98b7-b3c70179e032
-- title:
--   GD: norm map le one
-- statement:
--   The GD construction uses the norm map le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/Inertia.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/Inertia.lean#L44-L52

import Definitions.hex_fa.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementE
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_4f.hex_9e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Inertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.L2.Th1.GD.norm_map_le_one {E : Type} [Field E] [NumberField E] (ψ : E →+* ℂ_[p]) (y : 𝓞 E) :
    ‖ψ (y : E)‖ ≤ 1 := by sorry
