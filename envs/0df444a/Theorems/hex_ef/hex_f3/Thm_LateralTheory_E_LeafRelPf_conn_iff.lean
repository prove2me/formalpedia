-- Prove2me | Theorems.hex_ef.hex_f3.Thm_LateralTheory_E_LeafRelPf_conn_iff
-- name    : LateralTheory.E.LeafRelPf.conn_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:29:27.481899+00:00
-- url     : https://prove2.me/theorems/eff39fa3-63bf-5fea-8c3f-5df419e3e409
-- title:
--   Leaf Rel Pf: conn iff
-- statement:
--   The Leaf Rel Pf construction uses the conn iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L157-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L157-L173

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

theorem LateralTheory.E.LeafRelPf.conn_iff (c : ℤ) :
    (∀ n : ℤ, (n < c - 1 → Function.Bijective (cpre (Cocycle.ofHom φ) M n n (zero_add n))) ∧
      (n < c → Function.Injective (cpre (Cocycle.ofHom φ) M n n (zero_add n)))) ↔
      ∀ n < c, Subsingleton (CohomologyClass (mappingCone φ) M n) := by sorry
