-- Prove2me | Theorems.hex_fa.hex_90.Thm_GlobalTheory_ThetaLinePure_exists_summable_decay
-- name    : GlobalTheory.ThetaLinePure.exists_summable_decay
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:19:24.606834+00:00
-- url     : https://prove2.me/theorems/fa90e17d-1e4e-5919-93d6-c477e746bc01
-- title:
--   Theta Line Pure: exists summable decay
-- statement:
--   The Theta Line Pure construction uses the exists summable decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasDerivAtThetaSumArchimedeanHeisenbergLine.lean#L37-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasDerivAtThetaSumArchimedeanHeisenbergLine.lean#L37-L89

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_ae.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpace
import Definitions.hex_f7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtThetaSumArchimedeanHeisenbergLine
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
noncomputable section
open GlobalTheory GlobalTheory.ThetaLinePure
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
variable {F : Type} [Field F] [NumberField F]
open scoped Classical

theorem GlobalTheory.ThetaLinePure.exists_summable_decay {κ : Type} [Fintype κ] {R : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ}
    (hR : R ∈ SB (κ → FiniteAdeleRing (𝓞 F) F)) : ∃ m : ℕ, ∀ a : κ → mixedEmbedding.mixedSpace F,
      Summable fun ξ : κ → F =>
        ‖R (fun i => algebraMap F (FiniteAdeleRing (𝓞 F) F) (ξ i))‖ / (1 + ‖(fun i => mixedEmbedding F (ξ i)) + a‖) ^ m := by sorry
