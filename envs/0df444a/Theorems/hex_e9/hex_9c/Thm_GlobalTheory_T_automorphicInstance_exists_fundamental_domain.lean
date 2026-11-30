-- Prove2me | Theorems.hex_e9.hex_9c.Thm_GlobalTheory_T_automorphicInstance_exists_fundamental_domain
-- name    : GlobalTheory.T.automorphicInstance_exists_fundamental_domain
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:06:25.116809+00:00
-- url     : https://prove2.me/theorems/e99c952a-df93-5ec6-aa95-8be604c0f15d
-- title:
--   T: automorphic Instance exists fundamental domain
-- statement:
--   The T construction uses the automorphic Instance exists fundamental domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutomorphicInstanceExistsFundamentalDomainStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutomorphicInstanceExistsFundamentalDomainStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ac.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicInstanceExistsFundamentalDomain
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_89.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicInstanceExistsFundamentalDomainStatement
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.automorphicInstance_exists_fundamental_domain : ∀ (I : AutInst) (μf : Measure I.Gf) [μf.IsHaarMeasure] [SigmaFinite μf], ∃ fund, I.IsFundDom (I.muA μf) fund := by sorry
