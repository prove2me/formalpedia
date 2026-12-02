-- Prove2me | Theorems.hex_e8.hex_0f.Thm_GlobalTheory_EtC_wExact_of_finiteType_iso
-- name    : GlobalTheory.EtC.wExact_of_finiteType_iso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:42:11.014022+00:00
-- url     : https://prove2.me/theorems/e80f663d-7282-52e4-9b03-f933a45d66b4
-- title:
--   Et C: w Exact of finite Type iso
-- statement:
--   The Et C construction uses the w Exact of finite Type iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoalternatingExactOfFiniteTypeIsoFilteredColimit.lean#L19-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoalternatingExactOfFiniteTypeIsoFilteredColimit.lean#L19-L37

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatFilteredColimitFiniteTypeStatement
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsColimitLeftFuncAndCechConerveLevels
import Definitions.hex_10.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechConerveObjFiniteTypeInt
import Definitions.hex_6a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WExactColimit
import Definitions.hex_67.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WExactCongr
import Definitions.hex_d1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoalternatingExactOfFiniteTypeIsoFilteredColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.wExact_of_finiteType_iso (N M : CommRingCat.{0} ⥤ AddCommGrpCat.{1}) (ε : N ⟶ M)
    (hN : PreservesFilteredColimitsOfSize.{0, 0} N)
    (hε : ∀ A : CommRingCat.{0}, Algebra.FiniteType ℤ A → IsIso (ε.app A))
    (hM : ∀ (A B : CommRingCat.{0}) (g : A ⟶ B), EtFF g → WExact M (coAug g)) :
    ∀ (A B : CommRingCat.{0}) (g : A ⟶ B), EtFF g → WExact N (coAug g) := by sorry
