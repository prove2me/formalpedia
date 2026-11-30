-- Prove2me | Theorems.hex_e4.hex_40.Thm_GlobalTheory_LvT_PendExample_nfAll_pos
-- name    : GlobalTheory.LvT.PendExample.nfAll_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:49:12.481145+00:00
-- url     : https://prove2.me/theorems/e44049af-cd3e-5f42-8230-961ae508a925
-- title:
--   Pend Example: nf All pos
-- statement:
--   The Pend Example construction uses the nf All pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsIntegralPendingObjectSymmetricFormsLevel.lean#L144-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsIntegralPendingObjectSymmetricFormsLevel.lean#L144-L151

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_74.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsBranchingCoordinatesIff
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemberFormsNonempty
import Definitions.hex_43.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsIntegralPendingObjectSymmetricFormsLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.PendExample
open Formalism.BasicNotions Classical NumberField GlobalTheory.MemberTorsor
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)

theorem GlobalTheory.LvT.PendExample.nfAll_pos {ι : Type} [Fintype ι] {n : ℕ} (l : ι → DomWeight n) {p : MvPolynomial (ι × Fin n × Fin n) ℂ}
    (hp : p ≠ 0) : 0 < (nfAll l p p).re := by sorry
