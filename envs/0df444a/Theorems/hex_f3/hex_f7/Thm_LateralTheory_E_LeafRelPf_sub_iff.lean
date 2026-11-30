-- Prove2me | Theorems.hex_f3.hex_f7.Thm_LateralTheory_E_LeafRelPf_sub_iff
-- name    : LateralTheory.E.LeafRelPf.sub_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:29:14.117988+00:00
-- url     : https://prove2.me/theorems/f3f79018-8386-5621-b21c-aa3b23861e0e
-- title:
--   Leaf Rel Pf: sub iff
-- statement:
--   The Leaf Rel Pf construction uses the sub iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L93-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L93-L107

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafRelPf
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] {A B : CochainComplex C ℤ} (φ : A ⟶ B)
  [HomologicalComplex.HasHomotopyCofiber φ] (M : CochainComplex C ℤ)

theorem LateralTheory.E.LeafRelPf.sub_iff (X : CochainComplex C ℤ) (n m : ℤ) (hm : m + 1 = n) :
    Subsingleton (CohomologyClass X M n) ↔
      ∀ z : Cochain X M n, δ n (n + 1) z = 0 → ∃ y : Cochain X M m, δ m n y = z := by sorry
