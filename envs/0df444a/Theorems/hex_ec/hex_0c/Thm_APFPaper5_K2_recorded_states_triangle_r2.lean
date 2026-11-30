-- Prove2me | Theorems.hex_ec.hex_0c.Thm_APFPaper5_K2_recorded_states_triangle_r2
-- name    : APFPaper5.K2.recorded_states_triangle_r2
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-22T16:02:00.267817+00:00
-- url     : https://prove2.me/theorems/ec0c7b1b-a8d4-4e09-9aee-db9fa497abc8
-- title:
--   recorded states triangle
-- statement:
--   Scope and conditions: Recorded classes are indicators of the records kept by the true members of a supplied family. Their self-overlap equals supplied kept cost; nonnegative weights imply the record-ledger triangle inequality and exclude the stated turn table for 0<t<1. The relocated definitions and successor theorem records preserve old native versions and dependents. No statement identifies these recorded classes with a complete physical state or establishes a physical carrier.
--
--   Exact source statement:
--
--   theorem recorded_states_triangle [Fintype W] (w : W → ℝ) (hw : ∀ a, 0 ≤ w a)
--       (keeps : Finset D → W → Bool) (reads : D → X → Bool) (S : Finset D) (x y z : X) :
--       recordForm w (recordedClass keeps reads S x) (recordedClass keeps reads S y) +
--           recordForm w (recordedClass keeps reads S x) (recordedClass keeps reads S z) -
--           recordForm w (recordedClass keeps reads S y) (recordedClass keeps reads S z) ≤
--         recordForm w (recordedClass keeps reads S x) (recordedClass keeps reads S x)
--
--   Source parameters:
--
--   universe uX uD uW
--   variable {X : Type uX} {D : Type uD} {W : Type uW}
-- source:
--   ['Theorems.Thm_APFPaper5_K2_recorded_classes:177; USB pullbacks v58 batch B; SHA-256 723174b6a77f546ff3e254cbe18930f113fce520b6db9d0ac87f426580d1edbd']

import Definitions.hex_d9.hex_79.Def_APFPaper5_K2_RecordedClass
import Theorems.hex_59.hex_99.Thm_APFPaper5_K2_ind_mul_self
import Theorems.hex_c1.hex_43.Thm_APFPaper5_K2_keptClass_cost_r2
import Theorems.hex_f2.hex_66.Thm_APFPaper5_K2_keptClass_union_of_disjoint_r2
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
universe apfNative_uX apfNative_uD apfNative_uW

theorem APFPaper5.K2.recorded_states_triangle_r2 :
∀ {X : Type apfNative_uX} {D : Type apfNative_uD} {W : Type apfNative_uW} [inst : Fintype.{apfNative_uW} W]
  (w : W → Real)
  (hw :
    ∀ (a : W),
      @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (w a))
  (keeps : Finset.{apfNative_uD} D → W → Bool) (reads : D → X → Bool) (S : Finset.{apfNative_uD} D) (x y z : X),
  @LE.le.{0} Real Real.instLE
    (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
        (@APFPaper5.K2.recordForm.{apfNative_uW} W inst w
          (@APFPaper5.K2.recordedClass.{apfNative_uX, apfNative_uD, apfNative_uW} X D W keeps reads S x)
          (@APFPaper5.K2.recordedClass.{apfNative_uX, apfNative_uD, apfNative_uW} X D W keeps reads S y))
        (@APFPaper5.K2.recordForm.{apfNative_uW} W inst w
          (@APFPaper5.K2.recordedClass.{apfNative_uX, apfNative_uD, apfNative_uW} X D W keeps reads S x)
          (@APFPaper5.K2.recordedClass.{apfNative_uX, apfNative_uD, apfNative_uW} X D W keeps reads S z)))
      (@APFPaper5.K2.recordForm.{apfNative_uW} W inst w
        (@APFPaper5.K2.recordedClass.{apfNative_uX, apfNative_uD, apfNative_uW} X D W keeps reads S y)
        (@APFPaper5.K2.recordedClass.{apfNative_uX, apfNative_uD, apfNative_uW} X D W keeps reads S z)))
    (@APFPaper5.K2.recordForm.{apfNative_uW} W inst w
      (@APFPaper5.K2.recordedClass.{apfNative_uX, apfNative_uD, apfNative_uW} X D W keeps reads S x)
      (@APFPaper5.K2.recordedClass.{apfNative_uX, apfNative_uD, apfNative_uW} X D W keeps reads S x)) := by sorry
