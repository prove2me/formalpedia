-- Prove2me | Theorems.hex_fa.hex_f9.Thm_GlobalTheory_UAut_DopComp_dop_dop
-- name    : GlobalTheory.UAut.DopComp.dop_dop
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T22:48:30.557568+00:00
-- url     : https://prove2.me/theorems/faf99317-8828-5300-8bdd-9842310e97ea
-- title:
--   Dop Comp: dop dop
-- statement:
--   The Dop Comp construction uses the dop dop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DopEqSum.lean#L38-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DopEqSum.lean#L38-L52

import Mathlib
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportWordMul
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_ae.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DopEqSum
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory GlobalTheory.UAut GlobalTheory.UAut.DopComp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.UAut.DopComp.dop_dop {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (f : GAd σ J → ℂ) (hf : IsSm σ J f)
    (w z : List (ℝ → GAd σ J) →₀ ℂ) (hw : ∀ l ∈ w.support, ∀ γ ∈ l, IsRealLine σ J γ)
    (hz : ∀ l ∈ z.support, ∀ γ ∈ l, IsRealLine σ J γ) :
    IsSm σ J (dop z f) ∧ dop w (dop z f) = dop (wordMul w z) f := by sorry
