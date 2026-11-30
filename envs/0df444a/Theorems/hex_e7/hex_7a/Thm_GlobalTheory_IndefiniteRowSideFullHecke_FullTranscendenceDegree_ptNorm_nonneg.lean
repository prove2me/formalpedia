-- Prove2me | Theorems.hex_e7.hex_7a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FullTranscendenceDegree_ptNorm_nonneg
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.FullTranscendenceDegree.ptNorm_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:14:14.370951+00:00
-- url     : https://prove2.me/theorems/e77a8646-3037-5d62-abef-72e5289e4a02
-- title:
--   Full Transcendence Degree: pt Norm nonneg
-- statement:
--   The Full Transcendence Degree construction uses the pt Norm nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/FullTranscendenceDegree.lean#L73-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/FullTranscendenceDegree.lean#L73-L75

import Mathlib
import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_9c.hex_0c.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAtExtExtAll
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_92.hex_55.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FullTranscendenceDegree
import Theorems.hex_08.hex_c7.Thm_Formalism_L2_Pj_ptNorm_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FullTranscendenceDegree
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
  Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j)

theorem GlobalTheory.IndefiniteRowSideFullHecke.FullTranscendenceDegree.ptNorm_nonneg (σ : T.Q.c.F →+* ℂ) (u : WeightFamilies.Wt D j) (F : CuspAt h j u) (p : FPt (T.U j σ).X) :
    0 ≤ ptNorm h j σ u F p := by sorry
