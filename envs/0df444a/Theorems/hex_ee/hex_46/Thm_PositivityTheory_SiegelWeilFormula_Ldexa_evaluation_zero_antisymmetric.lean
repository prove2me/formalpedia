-- Prove2me | Theorems.hex_ee.hex_46.Thm_PositivityTheory_SiegelWeilFormula_Ldexa_evaluation_zero_antisymmetric
-- name    : PositivityTheory.SiegelWeilFormula.Ldexa.evaluation_zero_antisymmetric
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:43:11.141239+00:00
-- url     : https://prove2.me/theorems/ee466977-0cdd-5204-8e7a-160f6032630c
-- title:
--   Ldexa: evaluation zero antisymmetric
-- statement:
--   The Ldexa construction uses the evaluation zero antisymmetric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/BilinearFormExamples/AdelicCoordinatesEvalZeroFormMemAdmissible.lean#L164-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/BilinearFormExamples/AdelicCoordinatesEvalZeroFormMemAdmissible.lean#L164-L179

import Definitions.hex_c4.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SDarb
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_42.hex_24.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_BilinearFormExamples_AdelicCoordinatesEvalZeroFormMemAdmissible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexa
open PositivityTheory.SiegelWeilFormula.Ald
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
set_option linter.unusedSectionVars false

theorem PositivityTheory.SiegelWeilFormula.Ldexa.evaluation_zero_antisymmetric {m n : ℕ} {σ : E →ₐ[F] E} (bs : Module.Basis (Fin 2) F E) (A : Spc F E m) (Y : Spc F E n)
    (b : GL (Fin n ⊕ Fin n) E) (hb : IsFrame2 σ Y b)
    (dd : Darboux (symp (R := AF F) (cA σ) (-1) (incM F A.J) (dbl (incM F Y.J))) (Fin m × Fin n × Fin 2))
    (hd : IsAdapted bs A Y b dd) (ψ : AddChar (AF F) ℂ) (hψ : ∀ x : F, ψ (algebraMap F (AF F) x) = 1)
    (Φ : (Fin m × Fin n × Fin 2 → AF F) → ℂ) (y : Matrix (Fin m) (Fin n) E) :
    ev0 _ (dd.rho ψ (incM F (Matrix.fromCols y (-y))) Φ) = Φ fun k => algebraMap F (AF F) (xiEquiv bs b hb y k) := by sorry
