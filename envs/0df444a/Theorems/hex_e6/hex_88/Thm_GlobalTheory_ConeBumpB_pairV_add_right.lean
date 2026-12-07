-- Prove2me | Theorems.hex_e6.hex_88.Thm_GlobalTheory_ConeBumpB_pairV_add_right
-- name    : GlobalTheory.ConeBumpB.pairV_add_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:34:04.59737+00:00
-- url     : https://prove2.me/theorems/e6883b04-9a06-5cc2-b7bc-952917df6a67
-- title:
--   Cone Bump B: pair V add right
-- statement:
--   The Cone Bump B construction uses the pair V add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ConeBumpB.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ConeBumpB.lean#L65-L69

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientIdeleScaling
import Definitions.hex_41.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrablePowerNormCompact
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConeBumpB
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.VanishLoc (liftT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n n₁ d d₁ : ℕ}

theorem GlobalTheory.ConeBumpB.pairV_add_right (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (v : Pl F) (x y y' : Fin n → Fv F v ⊗[F] E) :
    pairV σ J v x (y + y') = pairV σ J v x y + pairV σ J v x y' := by sorry
