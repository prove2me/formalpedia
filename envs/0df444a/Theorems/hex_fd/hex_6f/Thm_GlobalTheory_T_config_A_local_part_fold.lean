-- Prove2me | Theorems.hex_fd.hex_6f.Thm_GlobalTheory_T_config_A_local_part_fold
-- name    : GlobalTheory.T.config_A_local_part_fold
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:07.9813+00:00
-- url     : https://prove2.me/theorems/fd6f2c76-6ac5-5b2e-bece-ad40ba888d88
-- title:
--   T: config A local part fold
-- statement:
--   The T construction uses the config A local part fold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalPartFoldStatement.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalPartFoldStatement.lean#L10-L18

import Mathlib
import Definitions.hex_15.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartFold
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_04.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartFoldStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.config_A_local_part_fold : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ ei ev, IsLocPart G.M G₁.M e ei ev →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W),
    IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ g ∈ UAt σ G.V (evI F), ∀ (w : Matrix (Fin (b + 2)) (Fin (b + 2 + a')) (AE F E)) (f : SInf F (Fin (b + 2) × Fin (b + 2 + a'))),
      locOpInf (om (g, 1)) (locOpInf (G.M.co.rho B.ψ (partInf F w)) f) =
        locOpInf (G.M.co.rho B.ψ (partInf F (actAB (cA σ) ((g, 1) : UA σ G.V.J × UA σ G.W.J) w))) (locOpInf (om (g, 1)) f) := by sorry
