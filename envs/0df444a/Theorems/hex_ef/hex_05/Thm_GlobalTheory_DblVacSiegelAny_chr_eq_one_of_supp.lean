-- Prove2me | Theorems.hex_ef.hex_05.Thm_GlobalTheory_DblVacSiegelAny_chr_eq_one_of_supp
-- name    : GlobalTheory.DblVacSiegelAny.chr_eq_one_of_supp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:15:22.642667+00:00
-- url     : https://prove2.me/theorems/ef05119b-45f4-5561-bae5-c9ad44ad5372
-- title:
--   Dbl Vac Siegel Any: chr eq one of supp
-- statement:
--   The Dbl Vac Siegel Any construction uses the chr eq one of supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoubledVacuumEigenvalueEqOneSplitPlace.lean#L35-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoubledVacuumEigenvalueEqOneSplitPlace.lean#L35-L65

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_4f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalStabilizerDoubledVacuumEigenvalueEqOne
import Definitions.hex_82.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubledVacuumEigenvalueEqOneSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacSiegelAny
open GlobalTheory.DblVacSiegel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.DblVacSiegelAny.chr_eq_one_of_supp (χ : Chr F E) (S : Finset (HeightOneSpectrum (𝓞 E))) (hχ : ∀ P ∈ S, UnrAt χ P)
    (x : (AE F E)ˣ) (h1 : infTens F E x = 1) (hoff : ∀ P ∉ S, piE F P (x : AE F E) = 1)
    (hu : ∀ P ∈ S, Valued.v (piE F P (x : AE F E)) = 1) : χ x = 1 := by sorry
