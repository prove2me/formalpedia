-- Prove2me | Theorems.hex_e7.hex_8a.Thm_GlobalTheory_FixGen_fix_even
-- name    : GlobalTheory.FixGen.fix_even
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:32:24.227828+00:00
-- url     : https://prove2.me/theorems/e78a5fc5-416e-5daf-8679-266a7acd7d18
-- title:
--   Fix Gen: fix even
-- statement:
--   The Fix Gen construction uses the fix even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FixedFockDegreeSpan.lean#L113-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FixedFockDegreeSpan.lean#L113-L119

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixPartEqBotOfLt
import Definitions.hex_9b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeOddMapLe
import Definitions.hex_b4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerUpperFixedPart
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLinePolynomialKFixedStatement
import Definitions.hex_e1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeKFixedReductionStatement
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedFockDegreeSpan
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.FixGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.FixGen.fix_even : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf →
      ∀ k : ℕ, ∀ f ∈ fockDeg G.M B.ψ B.emb (fixDeg B G.M om + 2 * k + 2), IsKFix B om f →
        f ∈ fockDeg G.M B.ψ B.emb (fixDeg B G.M om + 2 * k + 1) ⊔ Submodule.span ℂ
          {f₁ | ∃ γ ∈ Lines σ G.W, ∃ g ∈ fockDeg G.M B.ψ B.emb (fixDeg B G.M om + 2 * k + 1), IsKFix B om g ∧
            ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) g f₁} := by sorry
