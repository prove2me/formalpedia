-- Prove2me | Theorems.hex_dc.hex_c1.Thm_GlobalTheory_ThK_LawSep_lawSep
-- name    : GlobalTheory.ThK.LawSep.lawSep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:43:29.58474+00:00
-- url     : https://prove2.me/theorems/dcc19a1d-dd91-5f3f-906b-4fc38173512e
-- title:
--   Law Sep: law Sep
-- statement:
--   The Law Sep construction uses the law Sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviCharacterModulus.lean#L15-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviCharacterModulus.lean#L15-L52

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCmStatement
import Definitions.hex_47.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleCharacterValueStatement
import Definitions.hex_ae.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsElementAngleNontrivialStatement
import Definitions.hex_02.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviCharacterModulus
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LawSep

theorem GlobalTheory.ThK.LawSep.lawSep : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ X om om', IsTriple B G X om om' →
      ∃ (t : (AE F E)ˣ) (m : UA σ G.W.J), IsLevi (W₁ := G₁.W) H' t 1 m ∧
        (X.α t : ℂ) * (((absE F E t : ℝ) ^ ((a' : ℝ) / 2) : ℝ) : ℂ) ≠ (X.β t : ℂ) * (((absE F E t : ℝ) ^ (((b + 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by sorry
