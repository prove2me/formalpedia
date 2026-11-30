-- Prove2me | Theorems.hex_f8.hex_9f.Thm_P2M_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_hkc__76d73e6f0b15
-- name    : P2M_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_hkc__76d73e6f0b15
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:57.057835+00:00
-- url     : https://prove2.me/theorems/f89f2f8d-b968-5487-b051-f2c7a18e8bfd
-- title:
--   P2 M Lateral Theory Cohomological Purity Equivalence Of Excision hkc  76d73e6f0b15: P2 M Lateral Theory Cohomological Purity Equivalence Of Excision hkc  76d73e6f0b15
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Equivalence Of Excision hkc  76d73e6f0b15 construction uses the P2 M Lateral Theory Cohomological Purity Equivalence Of Excision hkc  76d73e6f0b15 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEqvOfExcPf.lean#L57-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEqvOfExcPf.lean#L57-L58

import Definitions.hex_98.hex_c8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcLevelPf
import Definitions.hex_61.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEqvOfExcPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC AlgebraicGeometry CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.EquivalenceOfExcision
variable (R : Type) [CommRing R]

theorem P2M_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_hkc__76d73e6f0b15 (R : Type) [CommRing R] {K L M : Cx R} (f : K ⟶ L) (g : L ⟶ M) (F : Shv R) (n : ℤ) (x : HK R M F n) :
    HK.pull R (f ≫ g) F n x = HK.pull R f F n (HK.pull R g F n x) := by sorry

alias «LateralTheory».«CohomologicalPurity».«EquivalenceOfExcision».«hkc'» := P2M_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_hkc__76d73e6f0b15
