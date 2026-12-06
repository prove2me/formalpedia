-- Prove2me | Theorems.hex_dc.hex_1e.Thm_GlobalTheory_UAut_CentralComm_IsSmFamily_foldr
-- name    : GlobalTheory.UAut.CentralComm.IsSmFamily.foldr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:33:03.381903+00:00
-- url     : https://prove2.me/theorems/dc1e4e20-6241-5da6-a68e-f4ef1d04181d
-- title:
--   Is Sm Family: foldr
-- statement:
--   The Is Sm Family construction uses the foldr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralOperatorCommutesLineDerivative.lean#L105-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralOperatorCommutesLineDerivative.lean#L105-L117

import Mathlib
import Definitions.hex_84.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompFinEqZeroOfAt
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOperatorCommutesLineDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.UAut GlobalTheory.UAut.CentralComm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
omit [NumberField E]

theorem GlobalTheory.UAut.CentralComm.IsSmFamily.foldr {u : ℝ → GAd σ J → ℂ} (hu : IsSmFamily σ J u) :
    ∀ l : List (ℝ → GAd σ J), (∀ γ ∈ l, IsRealLine σ J γ) →
      IsSmFamily σ J (fun s => l.foldr SiegelSet.lineDer (u s)) ∧
      (fun x => deriv (fun s => l.foldr SiegelSet.lineDer (u s) x) 0) =
        l.foldr SiegelSet.lineDer fun x => deriv (fun s => u s x) 0
  := by sorry
