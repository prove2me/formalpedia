-- Prove2me | Theorems.hex_ef.hex_be.Thm_GlobalTheory_LamSupp_pair_uStar
-- name    : GlobalTheory.LamSupp.pair_uStar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:45:06.374219+00:00
-- url     : https://prove2.me/theorems/efbec55a-9eeb-5c07-bae6-caab8f362e73
-- title:
--   Lam Supp: pair u Star
-- statement:
--   The Lam Supp construction uses the pair u Star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriplePairLocalPartCaseA.lean#L122-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriplePairLocalPartCaseA.lean#L122-L139

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_a7.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLocallyConstant
import Definitions.hex_97.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientTendstoZero
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientIdeleScaling
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompact
import Definitions.hex_3c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalUnitLevi
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_01.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeALocalPartHypothesisStatement
import Definitions.hex_1a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairLocalPartCaseA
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.LamSupp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n n₁ d d₁ : ℕ}
open GlobalTheory.ConeSoB

theorem GlobalTheory.LamSupp.pair_uStar {σ : E →ₐ[F] E} (B : Base F E) {b a' : ℕ} (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')) (hC : CfgA B G G₁ H H') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (hT : IsTriple B G X om om') (v : Pl F) (x t : Fv F v ⊗[F] E) :
    (GlobalTheory.LatVac.locCo G.M.co v (GlobalTheory.VanishLoc.uAt H H' v x)).1 ⬝ᵥ
                 (GlobalTheory.LatVac.locCo G.M.co v (uStar σ H H' (GlobalTheory.VanishLoc.liftT v t))).2 -
      (GlobalTheory.LatVac.locCo G.M.co v (uStar σ H H' (GlobalTheory.VanishLoc.liftT v t))).1 ⬝ᵥ
        (GlobalTheory.LatVac.locCo G.M.co v (GlobalTheory.VanishLoc.uAt H H' v x)).2 =
      Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (x * t) := by sorry
