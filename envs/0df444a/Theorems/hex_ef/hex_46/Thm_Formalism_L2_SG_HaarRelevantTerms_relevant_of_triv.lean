-- Prove2me | Theorems.hex_ef.hex_46.Thm_Formalism_L2_SG_HaarRelevantTerms_relevant_of_triv
-- name    : Formalism.L2.SG.HaarRelevantTerms.relevant_of_triv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:57:49.397345+00:00
-- url     : https://prove2.me/theorems/ef46e2f1-f612-5e4c-9f09-64d84ac56214
-- title:
--   Haar Relevant Terms: relevant of triv
-- statement:
--   The Haar Relevant Terms construction uses the relevant of triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HaarRelevantTerms.lean#L29-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HaarRelevantTerms.lean#L29-L42

import Mathlib
import Definitions.hex_8b.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HaarPushforward
import Definitions.hex_11.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MapConjOfBounded
import Definitions.hex_a0.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HaarRelevantTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open MeasureTheory Topology NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.L2.SG.KappaOffDiagonal Formalism.L2.SG.TermOp.Vanish Formalism.L2.SG.CovariantRepresentation Formalism.L2.SG.HaarPushforward
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.HaarRelevantTerms

theorem Formalism.L2.SG.HaarRelevantTerms.relevant_of_triv (hNR : NonRelCharC) {D : D7} {X : HidaSetting D} (Y : Full X) {u u' : D.what₂.Word}
    (t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'))
    (hχ : ∀ r ∈ Rset t, X.psiInfU u r * starRingEnd ℂ (X.psiInfU u' (t.pt.1⁻¹ * r * t.pt.1)) = 1) :
    t.relevant := by sorry
