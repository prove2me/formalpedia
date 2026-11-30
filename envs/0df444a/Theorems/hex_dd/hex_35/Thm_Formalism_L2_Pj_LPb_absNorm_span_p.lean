-- Prove2me | Theorems.hex_dd.hex_35.Thm_Formalism_L2_Pj_LPb_absNorm_span_p
-- name    : Formalism.L2.Pj.LPb.absNorm_span_p
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:41:25.936416+00:00
-- url     : https://prove2.me/theorems/dd35b49b-4f13-571e-a96c-5a7ab0cbf0d1
-- title:
--   LPb: abs Norm span p
-- statement:
--   The LPb construction uses the abs Norm span p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LevelPb.lean#L123-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LevelPb.lean#L123-L126

import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Polynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open Formalism.L2.Pj.LPb
variable (D : D7)

theorem Formalism.L2.Pj.LPb.absNorm_span_p (p : ℕ) : Ideal.absNorm (Ideal.span {(p : 𝓞 D.host.K)}) = p ^ 2 := by sorry
