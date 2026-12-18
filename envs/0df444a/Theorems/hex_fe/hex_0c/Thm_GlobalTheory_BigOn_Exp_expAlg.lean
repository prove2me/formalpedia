-- Prove2me | Theorems.hex_fe.hex_0c.Thm_GlobalTheory_BigOn_Exp_expAlg
-- name    : GlobalTheory.BigOn.Exp.expAlg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:02:57.368237+00:00
-- url     : https://prove2.me/theorems/fe0c6512-c22c-577d-8046-812bc23d6fc5
-- title:
--   Exp: exp Alg
-- statement:
--   The Exp construction uses the exp Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialAlgebraicityFromReciprocity.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialAlgebraicityFromReciprocity.lean#L16-L18

import Mathlib
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjRootOfExp
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_24.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOfPowEqOne
import Definitions.hex_5b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaleRootOfPrintStatement
import Definitions.hex_0d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSeriesOfReciprocityHypothesesStatement
import Definitions.hex_7e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialAlgebraicityFromReciprocity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Exp

theorem GlobalTheory.BigOn.Exp.expAlg : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.RayClassFieldSt →
    GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels.SeriesRat → ExpAlg := by sorry
