-- Prove2me | Theorems.hex_ec.hex_6a.Thm_GlobalTheory_ConeTateSupp_symp_shift
-- name    : GlobalTheory.ConeTateSupp.symp_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:26:44.986621+00:00
-- url     : https://prove2.me/theorems/ec6a38ac-a55e-5fb2-bdec-143351823d9d
-- title:
--   Cone Tate Supp: symp shift
-- statement:
--   The Cone Tate Supp construction uses the symp shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleMatchedCompare.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleMatchedCompare.lean#L35-L46

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaReal
import Definitions.hex_af.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleMatchedCompare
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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeTateSupp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeTateSupp.symp_shift (hcm : IsCMExt F E σ) {n d n₁ d₁ : ℕ} {JX : Matrix (Fin n) (Fin n) E} {JW : Matrix (Fin d) (Fin d) E}
    (hJ : ∀ i j, σ (JW j i) = -JW i j) (H : Plane E n n₁) (H' : Plane E d d₁) (hH : form σ JX H.x H.y = 1)
    (hH' : form σ JW H'.x H'.y = 1) (l : AE F E) (a : AF F) (c : E) :
    symp (cA σ) (-1) (incM F JX) (incM F JW) (l • Matrix.vecMulVec (incV F H.x) (incV F H'.y))
      (a • inclR (F := F) (AF F) (σ c) • Matrix.vecMulVec (incV F H.y) (incV F H'.x)) =
      a * Algebra.trace (AF F) (AE F E) (l * inclR (F := F) (AF F) c) := by sorry
