-- Prove2me | Theorems.hex_e0.hex_46.Thm_P2M_GlobalTheory_CartanOne_hom_zero__0a67d5570258
-- name    : P2M_GlobalTheory_CartanOne_hom_zero__0a67d5570258
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:37:35.957155+00:00
-- url     : https://prove2.me/theorems/e046e610-5ba3-5bc5-a717-8b28b6283f91
-- title:
--   P2 M Global Theory Cartan One hom zero  0a67d5570258: P2 M Global Theory Cartan One hom zero  0a67d5570258
-- statement:
--   The P2 M Global Theory Cartan One hom zero  0a67d5570258 construction uses the P2 M Global Theory Cartan One hom zero  0a67d5570258 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanQuasiIsoOfLocalQuasiIsoBoundedBelowDescent.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanQuasiIsoOfLocalQuasiIsoBoundedBelowDescent.lean#L24-L24

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_fc.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanZero
import Definitions.hex_30.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeMapFApply
import Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExactAtOfProd
import Definitions.hex_b3.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanQuasiIsoOfLocalQuasiIsoBoundedBelowDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.CartanOne
variable {T : Type 1} [Category.{0} T]

theorem P2M_GlobalTheory_CartanOne_hom_zero__0a67d5570258 {A B : AddCommGrpCat.{1}} (f : A ⟶ B) : f (0 : A) = 0 := by sorry

alias «GlobalTheory».«CartanOne».«hom_zero'» := P2M_GlobalTheory_CartanOne_hom_zero__0a67d5570258
