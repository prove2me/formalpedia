-- Prove2me | Theorems.hex_e5.hex_7e.Thm_GlobalTheory_HeckeSplitGen_heckeChar_eq_one_of_split
-- name    : GlobalTheory.HeckeSplitGen.heckeChar_eq_one_of_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:10:11.874981+00:00
-- url     : https://prove2.me/theorems/e57e0115-3dd0-5988-85bb-990c0b603ff9
-- title:
--   Hecke Split Gen: hecke Char eq one of split
-- statement:
--   The Hecke Split Gen construction uses the hecke Char eq one of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharEqOneOfTrivialSplitPlacesCM.lean#L19-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharEqOneOfTrivialSplitPlacesCM.lean#L19-L41

import Mathlib
import Definitions.hex_11.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMDblR
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocF
import Definitions.hex_02.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIdeleCharTrivialCongruentOneModuloStatement
import Definitions.hex_6a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartEqOneMulInvMemSplitCongruenceIdelesStatement
import Definitions.hex_f8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSplitCongruenceIdelesOfFinPartEqOneStatement
import Definitions.hex_20.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharEqOneOfTrivialSplitPlacesCM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitGen

theorem GlobalTheory.HeckeSplitGen.heckeChar_eq_one_of_split : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ ν : (AF F ⊗[F] E)ˣ →* Circle, IsHeckeCharF ν →
      (∀ e, IsSplitIdemF σ e → ∀ x : (AF F ⊗[F] E)ˣ, (e + cAF σ e) * ((x : AF F ⊗[F] E) - 1) = (x : AF F ⊗[F] E) - 1 → ν x = 1) →
      ∀ x, ν x = 1 := by sorry
