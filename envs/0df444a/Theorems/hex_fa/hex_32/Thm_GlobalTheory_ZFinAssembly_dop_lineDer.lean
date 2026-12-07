-- Prove2me | Theorems.hex_fa.hex_32.Thm_GlobalTheory_ZFinAssembly_dop_lineDer
-- name    : GlobalTheory.ZFinAssembly.dop_lineDer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:00:58.252176+00:00
-- url     : https://prove2.me/theorems/fa32295f-5dad-5bb5-80ab-4b66e44de1cc
-- title:
--   ZFin Assembly: dop line Der
-- statement:
--   The ZFin Assembly construction uses the dop line Der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothModuleFiniteRank.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothModuleFiniteRank.lean#L37-L48

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineMemInfPointsStatement
import Definitions.hex_a6.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeCommTranslateStatement
import Definitions.hex_dd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothModuleFiniteRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.ZFinAssembly
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.ZFinAssembly.dop_lineDer {z : List (ℝ → GAd σ J) →₀ ℂ} (hz : IsCentral σ J z) {ψ : GAd σ J → ℂ} (hψ : IsSm σ J ψ)
    {β : ℝ → GAd σ J} (hβ : IsRealLine σ J β) : lineDer β (dop z ψ) = dop z (lineDer β ψ) := by sorry
