-- Prove2me | Theorems.hex_e2.hex_49.Thm_GlobalTheory_Hk3_HoweG_exists_intUnitary_of_gramClass
-- name    : GlobalTheory.Hk3.HoweG.exists_intUnitary_of_gramClass
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:44:47.933601+00:00
-- url     : https://prove2.me/theorems/e2493a66-d6af-5c82-b9e6-3a865dbdff05
-- title:
--   Howe G: exists int Unitary of gram Class
-- statement:
--   The Howe G construction uses the exists int Unitary of gram Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntUnitaryOfGramClass.lean#L17-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntUnitaryOfGramClass.lean#L17-L107

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_24.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsElementaryDivisorsIntegralPreimageLatticeStatement
import Definitions.hex_81.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeKernelLeOfMatrixLatticeIndexEqStatement
import Definitions.hex_7f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorColumnsIndependentModUniformizeStatement
import Definitions.hex_eb.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GramClassElementaryDivisorColumnsCongrStatement
import Definitions.hex_28.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWittTheoremModUniformizerPowStatement
import Definitions.hex_92.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntUnitaryOfGramClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.HoweG

theorem GlobalTheory.Hk3.HoweG.exists_intUnitary_of_gramClass : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q n n' : ℕ)
    (JS : GL (Fin n) L) (JT : GL (Fin n') L), Formalism.UG.IsUnramInv ϖ σ q → Odd q →
    JS ∈ Formalism.UG.GLint (Fin n) (Formalism.UG.intL L) → JT ∈ Formalism.UG.GLint (Fin n') (Formalism.UG.intL L) →
    (∀ i j, σ ((JS : Matrix (Fin n) (Fin n) L) i j) = (JS : Matrix (Fin n) (Fin n) L) j i) →
    (∀ i j, σ ((JT : Matrix (Fin n') (Fin n') L) i j) = (JT : Matrix (Fin n') (Fin n') L) j i) →
    ∀ x y : Matrix (Fin n') (Fin n) L,
    (∀ i j, (x * ((JS⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) * Matrix.transpose (x.map σ)) i j ∈ Formalism.UG.intL L) →
    GlobalTheory.Hk3.HoweG.HomA σ JS JT x y → GlobalTheory.Hk3.HoweG.GramEq σ JT x y → GlobalTheory.Hk3.HoweDuality.latIdx y = GlobalTheory.Hk3.HoweDuality.latIdx x →
    ∃ h : Formalism.UG.UJ σ (JT : Matrix (Fin n') (Fin n') L), (h : GL (Fin n') L) ∈ Formalism.UG.GLint (Fin n') (Formalism.UG.intL L) ∧
      ∀ i j, (y - ((h : GL (Fin n') L) : Matrix (Fin n') (Fin n') L) * x) i j ∈ Formalism.UG.intL L := by sorry
