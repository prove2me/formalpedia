-- Prove2me | Theorems.hex_df.hex_ca.Thm_Formalism_MainNotions_TestSideCounting_Ed_comm_eq
-- name    : Formalism.MainNotions.TestSideCounting.Ed_comm_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:50:28.551135+00:00
-- url     : https://prove2.me/theorems/dfcaacd3-2835-597c-88c9-c6c0283571e7
-- title:
--   Test Side Counting: Ed comm eq
-- statement:
--   The Test Side Counting construction uses the Ed comm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/OnePosOf.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/OnePosOf.lean#L13-L24

import Definitions.hex_76.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_LetterRowOperator
import Definitions.hex_6c.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePosOf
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.GradedWeylDivisibility
open Formalism.L2.G.Model (theta Hd nuL)
open Formalism.L2.G.Model.TS (fockR)

theorem Formalism.MainNotions.TestSideCounting.Ed_comm_eq (K : Type) [Field K] (m : ℕ) (vec : Bool) (d : ℕ) (a b : Fin (m + 1)) (X : Module.End K (VV K m d)) :
    Ed K (m + 1) d a b * X - X * Ed K (m + 1) d a b =
      if vec = true then letterRowOperator K m vec d a b * X - X * letterRowOperator K m vec d a b
      else -(letterRowOperator K m vec d b a * X - X * letterRowOperator K m vec d b a) := by sorry
