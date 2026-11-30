-- Prove2me | Theorems.hex_fd.hex_fa.Thm_GlobalTheory_LFun_InertChart_exists_norm
-- name    : GlobalTheory.LFun.InertChart.exists_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:06:21.053294+00:00
-- url     : https://prove2.me/theorems/fdfaad93-7aab-5a27-a0c0-8632d8ee39ee
-- title:
--   Inert Chart: exists norm
-- statement:
--   The Inert Chart construction uses the exists norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUniqueIsConjAt.lean#L254-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUniqueIsConjAt.lean#L254-L278

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqXModMonicOfAdicCompleteInvolution
import Definitions.hex_4b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMemIntegralUnitaryDoubleCosetOfGLnDoubleC
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
open GlobalTheory.LFun.InertChart
variable {σ : E →ₐ[F] E}
variable {h : w.under (𝓞 F) = v} {c : w.adicCompletion E →+* w.adicCompletion E}
variable {n : ℕ}

theorem GlobalTheory.LFun.InertChart.exists_norm {ϖ : w.adicCompletion E} {q : ℕ} (hU : IsUnramInv ϖ c q) {B : GL (Fin n) (w.adicCompletion E)}
    (hB : B ∈ KGL w n) (hB' : cT c B.1 = B.1) : ∃ k ∈ KGL w n, cT c k.1 * k.1 = B.1 := by sorry
