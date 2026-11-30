-- Prove2me | Theorems.hex_dc.hex_51.Thm_P2M_LateralTheory_E_LeafDiscPf_nat__81d712014b35
-- name    : P2M_LateralTheory_E_LeafDiscPf_nat__81d712014b35
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:08:34.786145+00:00
-- url     : https://prove2.me/theorems/dc51cde1-4161-5fb6-8f83-8a639661859c
-- title:
--   P2 M Lateral Theory E Leaf Disc Pf nat  81d712014b35: P2 M Lateral Theory E Leaf Disc Pf nat  81d712014b35
-- statement:
--   The P2 M Lateral Theory E Leaf Disc Pf nat  81d712014b35 construction uses the P2 M Lateral Theory E Leaf Disc Pf nat  81d712014b35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDiscPf.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDiscPf.lean#L65-L69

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

theorem P2M_LateralTheory_E_LeafDiscPf_nat__81d712014b35 {P Q : PSh} (g : P ⟶ Q) :
    (chains R).map (disc.map g) ≫ π R Q =
      π R P ≫ (HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).map ((free R).map g) := by sorry

alias «LateralTheory».«E».«LeafDiscPf».«natπ» := P2M_LateralTheory_E_LeafDiscPf_nat__81d712014b35
