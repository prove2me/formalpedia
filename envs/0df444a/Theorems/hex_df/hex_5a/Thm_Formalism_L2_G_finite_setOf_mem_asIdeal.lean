-- Prove2me | Theorems.hex_df.hex_5a.Thm_Formalism_L2_G_finite_setOf_mem_asIdeal
-- name    : Formalism.L2.G.finite_setOf_mem_asIdeal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:37:35.704141+00:00
-- url     : https://prove2.me/theorems/df5a3050-3fec-50d0-a61c-1e7cec42a4a0
-- title:
--   G: finite set Of mem as Ideal
-- statement:
--   The G construction uses the finite set Of mem as Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/FinIdx.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/FinIdx.lean#L17-L23

import Definitions.hex_00.hex_1c.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevFinIdxPI
import Definitions.hex_b5.hex_89.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FinIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.G.finite_setOf_mem_asIdeal {x : 𝓞 F} (hx : x ≠ 0) : {v : HeightOneSpectrum (𝓞 F) | x ∈ v.asIdeal}.Finite := by sorry
