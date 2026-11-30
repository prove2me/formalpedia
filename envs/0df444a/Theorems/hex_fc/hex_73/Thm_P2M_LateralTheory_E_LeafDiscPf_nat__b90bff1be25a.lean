-- Prove2me | Theorems.hex_fc.hex_73.Thm_P2M_LateralTheory_E_LeafDiscPf_nat__b90bff1be25a
-- name    : P2M_LateralTheory_E_LeafDiscPf_nat__b90bff1be25a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:08:54.004647+00:00
-- url     : https://prove2.me/theorems/fc73a545-ce6c-5e74-9e96-dac0e9f0b193
-- title:
--   P2 M Lateral Theory E Leaf Disc Pf nat  b90bff1be25a: P2 M Lateral Theory E Leaf Disc Pf nat  b90bff1be25a
-- statement:
--   The P2 M Lateral Theory E Leaf Disc Pf nat  b90bff1be25a construction uses the P2 M Lateral Theory E Leaf Disc Pf nat  b90bff1be25a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDiscPf.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDiscPf.lean#L59-L63

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_b8.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_LeafDiscPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC HomologicalComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafDiscPf
variable (R : Type) [CommRing R]

theorem P2M_LateralTheory_E_LeafDiscPf_nat__b90bff1be25a {P Q : PSh} (g : P ⟶ Q) :
    (HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).map ((free R).map g) ≫ ι R Q =
      ι R P ≫ (chains R).map (disc.map g) := by sorry

alias «LateralTheory».«E».«LeafDiscPf».«natι» := P2M_LateralTheory_E_LeafDiscPf_nat__b90bff1be25a
