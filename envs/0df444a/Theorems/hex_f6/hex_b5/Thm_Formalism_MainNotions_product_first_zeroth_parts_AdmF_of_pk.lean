-- Prove2me | Theorems.hex_f6.hex_b5.Thm_Formalism_MainNotions_product_first_zeroth_parts_AdmF_of_pk
-- name    : Formalism.MainNotions.product_first_zeroth_parts.AdmF_of_pk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:14:22.59196+00:00
-- url     : https://prove2.me/theorems/f6b57f15-6017-5418-a532-bc23da9445d5
-- title:
--   product first zeroth parts: Adm F of pk
-- statement:
--   The product first zeroth parts construction uses the Adm F of pk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1202-L1206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1202-L1206

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.product_first_zeroth_parts.AdmF_of_pk {eps : ℝ} (Fm : FamP eps) (C22 C₄ C₅ C3 : ℝ) (h22 : TaylorLogMetric.ConclusionOnFamily Fm C22)
    (h59 : UnusedSlot33.ConclusionOnFamily Fm C₄ C₅) (h24 : StandardLattice.FamilyPartFour Fm C3)
    (hT : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (i : Fm.Ix x) (u : (Fm.D x i).what₂.Word), IncidenceTransportConditions (Fm.D x i) u) :
    product_first_zeroth_parts.AdmF Fm := by sorry
