-- Prove2me | Theorems.hex_e1.hex_1b.Thm_GlobalTheory_IndLine_config_b_real_place_branch
-- name    : GlobalTheory.IndLine.config_b_real_place_branch
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:26:55.785034+00:00
-- url     : https://prove2.me/theorems/e11bb429-6a36-5931-a573-7e6ac1ed23f8
-- title:
--   Ind Line: config b real place branch
-- statement:
--   The Ind Line construction uses the config b real place branch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBRealPlaceH1Branch.lean#L56-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBRealPlaceH1Branch.lean#L56-L135

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_08.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaLiftCompatibleStatement
import Definitions.hex_64.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaLiftVanishingStatement
import Definitions.hex_9b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaLiftRecursionStatement
import Definitions.hex_be.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteCompactLeviLiftStatement
import Definitions.hex_a7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBRealPlaceH1Branch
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
open GlobalTheory GlobalTheory.IndLine

theorem GlobalTheory.IndLine.config_b_real_place_branch : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b)
    (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a (b + 2)) (Rf : FinMaps F a (b + 2))
      (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W) (R₁ : RealMaps F a b) (Rf₁ : FinMaps F a b),
      IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      ∃ π : R.Pi →ₗ[ℂ] R₁.Pi, (∀ x ∈ lowPartInf B G.M R.p, π x ∈ lowPartInf B G₁.M R₁.p) ∧
        ∀ φ : R.Pi →ₗ[ℂ] R₁.Pi, IsFrobInf B G.M G₁.M om om₁ R.p R₁.p H' X.β ((a : ℝ) / 2) φ →
          ∃ T : R₁.Pi →ₗ[ℂ] R₁.Pi, KEqOn B G₁.M om₁ R₁.p (lowPartInf B G₁.M R₁.p) T ∧
            ∀ x ∈ lowPartInf B G.M R.p, φ x = T (π x) := by sorry
