-- Prove2me | Theorems.hex_dc.hex_e7.Thm_Formalism_L2_Pj_I2FramePointLemmas_one_le_n_of_DF
-- name    : Formalism.L2.Pj.I2FramePointLemmas.one_le_n_of_DF
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T12:40:32.393254+00:00
-- url     : https://prove2.me/theorems/dce7d365-5494-52af-8993-a3b95a127652
-- title:
--   I2 Frame Point Lemmas: one le n of DF
-- statement:
--   The I2 Frame Point Lemmas construction uses the one le n of DF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ContDiffAtOfDiff.lean#L110-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ContDiffAtOfDiff.lean#L110-L122

import Definitions.hex_d2.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyHolds
import Definitions.hex_0d.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContDiffOfDifferentiableFd
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_a0.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ContDiffAtOfDiff
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.I2FramePointLemmas
open ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.PullbackSections NumberField
open scoped ContDiff
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.Pj.I2FramePointLemmas.one_le_n_of_DF {n nb : ℕ} {dim : (E →+* ℂ) → ℕ} (bs : Fin nb → Block E n dim) (h : 1 ≤ DF bs) :
    1 ≤ n := by sorry
