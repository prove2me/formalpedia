-- Prove2me | Theorems.hex_dd.hex_76.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_comb_mem_segL
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.comb_mem_segL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:44:38.514223+00:00
-- url     : https://prove2.me/theorems/dd7656e9-4233-562b-a1ec-5c8a314054e7
-- title:
--   Standard Monomial Space: comb mem seg L
-- statement:
--   The Standard Monomial Space construction uses the comb mem seg L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1949-L1967
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1949-L1967

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.comb_mem_segL (m : ℤ → ℤ) (th : ℤ → ℝ) (e : PathInequality (segN F j)) :
    e ∈ segL F j m th ↔ ∃ i : Fin (segN F j), ¬ F.IsW j (segE F j i) ∧
      (e = (if Even (segE F j i) then PathInequality.mix i.succ i.castSucc (m (segE F j i))
          else PathInequality.mix i.castSucc i.succ (m (segE F j i))) ∨ e = PathInequality.nuGe i.castSucc ⌈th (segE F j i)⌉) := by sorry
