-- Prove2me | Theorems.hex_e8.hex_a5.Thm_APFPaper5_K2_recorded_states_triangle
-- name    : APFPaper5.K2.recorded_states_triangle
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-16T16:05:03.230848+00:00
-- url     : https://prove2.me/theorems/e8a5d781-669b-45e8-9d2c-73f93a9208e2
-- title:
--   recorded states triangle
-- statement:
--   Result: recorded states triangle. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem recorded_states_triangle [Fintype W] (w : W → ℝ) (hw : ∀ a, 0 ≤ w a)
--       (keeps : Finset D → W → Bool) (reads : D → X → Bool) (S : Finset D) (x y z : X) :
--       recordForm w (recordedClass keeps reads S x) (recordedClass keeps reads S y) +
--           recordForm w (recordedClass keeps reads S x) (recordedClass keeps reads S z) -
--           recordForm w (recordedClass keeps reads S y) (recordedClass keeps reads S z) ≤
--         recordForm w (recordedClass keeps reads S x) (recordedClass keeps reads S x)
--   ```
--
--   Module context and limits: A recorded class is the Boolean list of records kept by the listed distinctions that read true. Its cost identity is definitional and its three-class bound requires nonnegative weights. Excluding a supplied turnTable from such lists does not exclude physical quantum turns or address the unrecorded state.
--
--   Source scope parameters:
--
--   ```lean
--   universe uX uD uW
--   variable {X : Type uX} {D : Type uD} {W : Type uW}
--   ```
--
--   Public reference result; this record does not establish Foundation admission, physical K1–K4 closure, a forced transfer or Born-rule derivation.
-- source:
--   ['Theorems.Thm_APFPaper5_K2_recorded_classes:75; pullbacks v39; source SHA-256 7b838b50b1566bc7bd9006c2d2840d9424bf5e9bb2adceae18b87e8d3e911c2b']

import Definitions.hex_d9.hex_b0.Def_APFPaper5_K2_recorded_classes_Vocabulary
import Definitions.hex_f9.hex_ab.Def_APFPaper5_K2_StateClass
import Theorems.hex_ac.hex_b5.Thm_APFPaper5_K2_atomTable_eq_recordForm
import Theorems.hex_36.hex_33.Thm_APFPaper5_K2_tableForm_atomTable_eq_recordForm
import Theorems.hex_11.hex_84.Thm_APFPaper5_K2_activeClass_after_hold_of_no_turn
import Theorems.hex_92.hex_36.Thm_APFPaper5_K2_activeClass_after_turn
import Theorems.hex_04.hex_88.Thm_APFPaper5_K2_activeClass_cost
import Theorems.hex_0a.hex_b5.Thm_APFPaper5_K2_shared_record_counts_four
import Theorems.hex_cb.hex_1c.Thm_APFPaper5_K2_sideClass_after_hold
import Theorems.hex_3a.hex_d2.Thm_APFPaper5_K2_opposite_sides_cancel
import Theorems.hex_25.hex_52.Thm_APFPaper5_K2_keptClass_cost
import Theorems.hex_40.hex_27.Thm_APFPaper5_K2_keptClass_union_of_disjoint
import Definitions.hex_ac.hex_f3.Def_APFPaper5_K1_record_tables_and_turns_Vocabulary
import Theorems.hex_90.hex_84.Thm_APFPaper5_K1_atomTable_triangle
import Theorems.hex_89.hex_6b.Thm_APFPaper5_K1_atomTable_le_diag
import Theorems.hex_34.hex_8c.Thm_APFPaper5_K1_sourcePartyScore_triangle
import Theorems.hex_63.hex_12.Thm_APFPaper5_K1_turnTable_symm
import Theorems.hex_76.hex_c9.Thm_APFPaper5_K1_turnTable_breaks_triangle
import Theorems.hex_5a.hex_ad.Thm_APFPaper5_K1_no_record_ledger_has_turnTable
import Theorems.hex_39.hex_9b.Thm_APFPaper5_K1_no_three_distinctions_have_turnTable
import Theorems.hex_03.hex_74.Thm_APFPaper5_K1_turnTable_half_form
import Theorems.hex_f9.hex_fe.Thm_APFPaper5_K1_turnTable_half_nonneg
import Theorems.hex_b5.hex_f3.Thm_APFPaper5_K1_turnTable_half_faithful
import Theorems.hex_7f.hex_dc.Thm_APFPaper5_K1_ownTable_eq
import Theorems.hex_ee.hex_da.Thm_APFPaper5_K1_turnClass_negative
import Theorems.hex_f6.hex_4f.Thm_APFPaper5_K1_turnTable_on_classes

set_option autoImplicit false
open APFPaper5.K1

namespace APFPaper5.K2
end APFPaper5.K2
open APFPaper5
open APFPaper5.K2
universe uX uD uW
variable {X : Type uX} {D : Type uD} {W : Type uW}

theorem APFPaper5.K2.recorded_states_triangle [Fintype W] (w : W → ℝ) (hw : ∀ a, 0 ≤ w a)
    (keeps : Finset D → W → Bool) (reads : D → X → Bool) (S : Finset D) (x y z : X) :
    recordForm w (recordedClass keeps reads S x) (recordedClass keeps reads S y) +
        recordForm w (recordedClass keeps reads S x) (recordedClass keeps reads S z) -
        recordForm w (recordedClass keeps reads S y) (recordedClass keeps reads S z) ≤
      recordForm w (recordedClass keeps reads S x) (recordedClass keeps reads S x) := by sorry
