-- Prove2me | Theorems.hex_e4.hex_d6.Thm_GlobalTheory_LagrForm_Xv_fst_fst
-- name    : GlobalTheory.LagrForm.Xv_fst_fst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:07:54.777743+00:00
-- url     : https://prove2.me/theorems/e4d62681-e68f-52f8-8a22-6b630e4da716
-- title:
--   Lagr Form: Xv fst fst
-- statement:
--   The Lagr Form construction uses the Xv fst fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerLatticeDistributionContinuous.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerLatticeDistributionContinuous.lean#L109-L112

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_bd.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatIntegrable
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_6e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLatticeDistributionContinuous
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.LagrForm
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {r : ℕ}

theorem GlobalTheory.LagrForm.Xv_fst_fst (u : Fin r → (κ → F) × (κ → F)) (x : Fin r → AF F) (k : κ) :
    ((Xv u x).1 k).1 = ∑ j, (x j).1 * algebraMap F (InfiniteAdeleRing F) ((u j).1 k) := by sorry
