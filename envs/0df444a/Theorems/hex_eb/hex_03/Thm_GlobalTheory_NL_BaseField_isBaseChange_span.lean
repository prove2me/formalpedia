-- Prove2me | Theorems.hex_eb.hex_03.Thm_GlobalTheory_NL_BaseField_isBaseChange_span
-- name    : GlobalTheory.NL.BaseField.isBaseChange_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:34:48.70228+00:00
-- url     : https://prove2.me/theorems/eb039ebf-fb3f-560e-afe1-e3c5ab4f7105
-- title:
--   Base Field: is Base Change span
-- statement:
--   The Base Field construction uses the is Base Change span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsBaseChangeSpan.lean#L58-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsBaseChangeSpan.lean#L58-L68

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

theorem GlobalTheory.NL.BaseField.isBaseChange_span {A E M ι : Type} [CommRing A] [CommRing E] [Algebra A E] [AddCommGroup M] [Module A M]
    [Module E M] [IsScalarTower A E M] (c : Module.Basis ι E M) (hl : LinearIndependent A c) :
    IsBaseChange E (Submodule.span A (Set.range c)).subtype := by sorry
