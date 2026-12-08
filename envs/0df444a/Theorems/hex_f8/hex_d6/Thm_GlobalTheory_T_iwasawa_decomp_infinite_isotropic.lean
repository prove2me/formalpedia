-- Prove2me | Theorems.hex_f8.hex_d6.Thm_GlobalTheory_T_iwasawa_decomp_infinite_isotropic
-- name    : GlobalTheory.T.iwasawa_decomp_infinite_isotropic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:18:13.64403+00:00
-- url     : https://prove2.me/theorems/f8d6fd4c-f3c6-5e28-be05-8b775348076d
-- title:
--   T: iwasawa decomp infinite isotropic
-- statement:
--   The T construction uses the iwasawa decomp infinite isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompInfiniteIsotropicStatement.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompInfiniteIsotropicStatement.lean#L11-L15

import Mathlib
import Definitions.hex_53.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompInfiniteIsotropic
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_68.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompInfiniteIsotropicStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.iwasawa_decomp_infinite_isotropic : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) {n : ℕ} (W : Spc F E n) (r s : ℕ) (x : Fin n → E), IsCMExt F E σ → W.IsSkew σ B r s → x ≠ 0 →
    form σ W.J x x = 0 → ∀ g ∈ UAt σ W (evI F), ∃ (p : UA σ W.J) (t : (AE F E)ˣ), mat p *ᵥ incV F x = t.1 • incV F x ∧
      ∃ k ∈ KInf σ W B.emb, g = p * k := by sorry
