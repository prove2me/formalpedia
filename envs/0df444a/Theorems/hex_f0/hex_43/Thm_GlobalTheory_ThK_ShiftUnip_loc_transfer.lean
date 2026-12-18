-- Prove2me | Theorems.hex_f0.hex_43.Thm_GlobalTheory_ThK_ShiftUnip_loc_transfer
-- name    : GlobalTheory.ThK.ShiftUnip.loc_transfer
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T11:52:35.770269+00:00
-- url     : https://prove2.me/theorems/f0435b29-7896-5b59-9e54-0a191ce933c2
-- title:
--   Shift Unip: loc transfer
-- statement:
--   The Shift Unip construction uses the loc transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalTriplePlace.lean#L80-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalTriplePlace.lean#L80-L171

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_57.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfTensEqOfNeZero
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_de.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairEigenUnique
import Definitions.hex_28.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalInvarianceFirstOfHyp
import Definitions.hex_e1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMovesYByIotaAndX
import Definitions.hex_e1.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalTriplePlace
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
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
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ShiftUnip
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.ShiftUnip.loc_transfer {B : Base F E} {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁}
    {W₁ : Spc F E d₁} {M : Model σ X W} {M₁ : Model σ X₁ W₁} (hψ : Continuous B.ψ) (hM : M.IsGood B.ψ)
    {e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁}
    {ei : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n₁ × Fin d₁)}
    {ev : ∀ v : Pl F, ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] (Fin n₁ × Fin d₁ → Fv F v) → ℂ}
    (hloc : GlobalTheory.ThK.LemF.IsLocPart M M₁ e ei ev) (v : Pl F) (w w' : Matrix (Fin n) (Fin d) (AE F E))
    (h : ∀ Φ ∈ schA F (Fin n × Fin d), e (M.co.rho B.ψ (partFin v w) Φ) = e (M.co.rho B.ψ (partFin v w') Φ))
    {φ : (Fin n × Fin d → Fv F v) → ℂ} (hφ : φ ∈ SB (Fin n × Fin d → Fv F v)) :
    ev v (locOp v (M.co.rho B.ψ (partFin v w)) φ) = ev v (locOp v (M.co.rho B.ψ (partFin v w')) φ) := by sorry
