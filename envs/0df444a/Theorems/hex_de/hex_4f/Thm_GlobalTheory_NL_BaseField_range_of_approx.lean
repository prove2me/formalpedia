-- Prove2me | Theorems.hex_de.hex_4f.Thm_GlobalTheory_NL_BaseField_range_of_approx
-- name    : GlobalTheory.NL.BaseField.range_of_approx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:34:32.53076+00:00
-- url     : https://prove2.me/theorems/de4f4254-d267-5edf-9be2-a04b23042611
-- title:
--   Base Field: range of approx
-- statement:
--   The Base Field construction uses the range of approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsBaseChangeSpan.lean#L13-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsBaseChangeSpan.lean#L13-L44

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_38.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitSumTensorDualOfCrys
import Definitions.hex_63.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBaseChangeSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WachTensor
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.BaseField

theorem GlobalTheory.NL.BaseField.range_of_approx {E E' R : Type} [CommRing E] [CommRing E'] [CommRing R] (f : E →+* R) (f' : E' →+* R)
    (p : ℕ) (hc : IsPrecomplete (Ideal.span {(p : E')}) E') (hsep : ∀ x : R, (∀ k : ℕ, (p : R) ^ k ∣ x) → x = 0)
    (h : ∀ x, ∃ y z, f x = f' y + p * f z) (x : E) : ∃ y, f' y = f x := by sorry
