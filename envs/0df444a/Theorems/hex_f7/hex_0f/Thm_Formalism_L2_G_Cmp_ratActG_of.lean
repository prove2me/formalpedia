-- Prove2me | Theorems.hex_f7.hex_0f.Thm_Formalism_L2_G_Cmp_ratActG_of
-- name    : Formalism.L2.G.Cmp.ratActG_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:13:22.513129+00:00
-- url     : https://prove2.me/theorems/f70fc17e-43c3-55c3-bf58-c842c0aa1d52
-- title:
--   Cmp: rat Act G of
-- statement:
--   The Cmp construction uses the rat Act G of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/RatActGOf.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/RatActGOf.lean#L57-L66

import Definitions.hex_80.hex_4f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOf
import Definitions.hex_ef.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MapNatActR
import Definitions.hex_3c.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RatActGOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G
variable {p : ℕ} (G : GAtP p) {LL : Type} [Field LL] (e : LL →+* G.Kf)

theorem Formalism.L2.G.Cmp.ratActG_of (h : RatLev G e) : RatActG G e := by sorry
