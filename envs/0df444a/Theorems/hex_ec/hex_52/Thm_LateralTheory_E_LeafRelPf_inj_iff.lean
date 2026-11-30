-- Prove2me | Theorems.hex_ec.hex_52.Thm_LateralTheory_E_LeafRelPf_inj_iff
-- name    : LateralTheory.E.LeafRelPf.inj_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:29:40.606121+00:00
-- url     : https://prove2.me/theorems/ec52a516-c182-5ac1-b39c-612555eadf9b
-- title:
--   Leaf Rel Pf: inj iff
-- statement:
--   The Leaf Rel Pf construction uses the inj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L110-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L110-L130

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
omit [HomologicalComplex.HasHomotopyCofiber φ]

theorem LateralTheory.E.LeafRelPf.inj_iff (n m : ℤ) (hm : m + 1 = n) :
    Function.Injective (cpre (Cocycle.ofHom φ) M n n (zero_add n)) ↔
      ∀ b : Cochain B M n, δ n (n + 1) b = 0 → ∀ g : Cochain A M m,
        δ m n g = (Cochain.ofHom φ).comp b (zero_add n) → ∃ y : Cochain B M m, δ m n y = b := by sorry
