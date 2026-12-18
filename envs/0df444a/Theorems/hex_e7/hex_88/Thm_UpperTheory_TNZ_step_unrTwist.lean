-- Prove2me | Theorems.hex_e7.hex_88.Thm_UpperTheory_TNZ_step_unrTwist
-- name    : UpperTheory.TNZ.step_unrTwist
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T09:58:53.873131+00:00
-- url     : https://prove2.me/theorems/e788f4ea-39d8-50a7-98fd-c5186721f6e1
-- title:
--   TNZ: step unr Twist
-- statement:
--   The TNZ construction uses the step unr Twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/UnramifiedTwist.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/UnramifiedTwist.lean#L30-L41

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_3e.hex_ac.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_UnramifiedTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ
open UnramifiedTwist

theorem UpperTheory.TNZ.step_unrTwist : UnramifiedTwistProp := by sorry
