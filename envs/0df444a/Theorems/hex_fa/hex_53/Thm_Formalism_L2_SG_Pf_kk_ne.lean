-- Prove2me | Theorems.hex_fa.hex_53.Thm_Formalism_L2_SG_Pf_kk_ne
-- name    : Formalism.L2.SG.Pf.kk_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:40:34.115846+00:00
-- url     : https://prove2.me/theorems/fa53c3ee-b7c7-52b6-af68-6699de42d552
-- title:
--   Pf: kk ne
-- statement:
--   The Pf construction uses the kk ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L248-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L248-L259

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Matrix NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem Formalism.L2.SG.Pf.kk_ne (Mo : Loc.Model F E) {m : ℕ} (a b : Loc.Pt E (m + 1)) (h : Mo.Kk (m + 1) a b ≠ 0) :
    ∃ c, Mo.BB a c ≠ 0 ∧ Mo.BB b c ≠ 0 := by sorry
