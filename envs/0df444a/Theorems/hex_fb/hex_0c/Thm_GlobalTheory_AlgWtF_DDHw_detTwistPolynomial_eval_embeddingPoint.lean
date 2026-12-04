-- Prove2me | Theorems.hex_fb.hex_0c.Thm_GlobalTheory_AlgWtF_DDHw_detTwistPolynomial_eval_embeddingPoint
-- name    : GlobalTheory.AlgWtF.DDHw.detTwistPolynomial_eval_embeddingPoint
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:46:33.854663+00:00
-- url     : https://prove2.me/theorems/fb0cefaf-4cea-5513-b4d7-1ecef76b2a8d
-- title:
--   DDHw: det Twist Polynomial eval embedding Point
-- statement:
--   The DDHw construction uses the det Twist Polynomial eval embedding Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightTensorDualRepDualHighestWeightAtEmbedding.lean#L349-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightTensorDualRepDualHighestWeightAtEmbedding.lean#L349-L374

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_34.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ExtremalFactsProofA
import Definitions.hex_13.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorDualRepDualHighestWeightAtEmbedding
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
open GlobalTheory GlobalTheory.AlgWtF GlobalTheory.AlgWtF.DDHw
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι] {K : Type} [Field K]

theorem GlobalTheory.AlgWtF.DDHw.detTwistPolynomial_eval_embeddingPoint (emb : ι → L →+* K) (hd : CMDist emb) (lam : ι → DomWeight n) (τ₀ : ι) (B : GL (Fin n) K) :
    MvPolynomial.eval (Formalism.L2.NX.evPtF (cL L) (emb τ₀) B) (twP emb lam) = detPow K n B (lam τ₀).detShift := by sorry
