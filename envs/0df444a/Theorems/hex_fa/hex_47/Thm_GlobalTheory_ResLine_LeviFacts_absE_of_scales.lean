-- Prove2me | Theorems.hex_fa.hex_47.Thm_GlobalTheory_ResLine_LeviFacts_absE_of_scales
-- name    : GlobalTheory.ResLine.LeviFacts.absE_of_scales
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T04:27:33.538667+00:00
-- url     : https://prove2.me/theorems/fa479771-0551-5c83-b075-ad901dfdd3ae
-- title:
--   Levi Facts: abs E of scales
-- statement:
--   The Levi Facts construction uses the abs E of scales property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviNormalizesUnipotentRadicalBis.lean#L122-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviNormalizesUnipotentRadicalBis.lean#L122-L146

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_86.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinResidueLine_af037336095268b2
import Definitions.hex_60.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotentRadicalBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.StdPar GlobalTheory.ResLine
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ResLine GlobalTheory.ResLine.LeviFacts
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
variable {X Y : Matrix (Fin n) (Fin r) E}

theorem GlobalTheory.ResLine.LeviFacts.absE_of_scales {x : Matrix (Fin n) (Fin 1) E} {L : Matrix (Fin 1) (Fin n) E} (hL : L * x = 1) {γ : GAd σ J}
    (hγ : γ ∈ ratPts σ J) {l : (AF F ⊗[F] E)ˣ} (e : Scales σ J x γ l) : absE F E l = 1 := by sorry
