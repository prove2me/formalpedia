-- Prove2me | Theorems.hex_ec.hex_1e.Thm_Formalism_MainNotions_SelectionLemmas_Pf_a_one_le
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.a_one_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:59:17.144018+00:00
-- url     : https://prove2.me/theorems/ec1e4873-273d-5580-b066-3626a380a600
-- title:
--   Pf: a one le
-- statement:
--   The Pf construction uses the a one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L429-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L429-L438

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r : ℕ} [NeZero n'] (X : Dat n' r) (p K : ℕ)
variable {X p K}

theorem Formalism.MainNotions.SelectionLemmas.Pf.a_one_le [NeZero r] (hX : X.Hyp p K) : 1 ≤ X.a := by sorry
