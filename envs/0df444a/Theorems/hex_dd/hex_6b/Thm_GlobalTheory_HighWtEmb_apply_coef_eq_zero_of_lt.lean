-- Prove2me | Theorems.hex_dd.hex_6b.Thm_GlobalTheory_HighWtEmb_apply_coef_eq_zero_of_lt
-- name    : GlobalTheory.HighWtEmb.apply_coef_eq_zero_of_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:57:33.623661+00:00
-- url     : https://prove2.me/theorems/dd6bd6a8-3c29-590b-80d2-dfa5b77fa402
-- title:
--   High Wt Emb: apply coef eq zero of lt
-- statement:
--   The High Wt Emb construction uses the apply coef eq zero of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApplyCoefEqZeroOfCol.lean#L264-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApplyCoefEqZeroOfCol.lean#L264-L301

import Mathlib
import Definitions.hex_15.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefHomGenHomMonomial
import Definitions.hex_41.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointRowWeightAntitoneOfMaxPotential
import Definitions.hex_34.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyCoefEqZeroOfCol
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_ca.hex_f5.Thm_PI_TermsAtPtFiniteW_HeisW_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.HighWt GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD
open scoped TensorProduct
open GlobalTheory GlobalTheory.HighWtEmb
variable (O : Type) [CommRing O] (N : ℕ)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (lam : ι → ℕ → ℕ)
variable {O N lam} {Gm : Type} [AddCommGroup Gm] [Module (alg O N lam) Gm] {R : Type} [CommRing R] [Algebra O R]
variable (c : ι → (Fin N × Fin N →₀ ℕ) → alg O N lam)
  (hc : ∀ τ m, (c τ m : Module.End O (NablaT O N lam)) = atN O N lam τ (coefEnd O N _ m))
  (ψ : Gm →+ R) (hψ : ∀ (c : O) z, ψ (algebraMap O (alg O N lam) c • z) = algebraMap O R c * ψ z)
include hc
include hψ

theorem GlobalTheory.HighWtEmb.apply_coef_eq_zero_of_lt (w : ι → Fin N → ℕ) (hmax : ∀ w' : ι → Fin N → ℕ, JointWt O N lam Gm w' → pot N w' ≤ pot N w)
    (h0 : ∀ τ v, v ≠ w τ → ∀ z, ψ (projA O N lam τ v • z) = 0) (τ : ι) (m : Fin N × Fin N →₀ ℕ)
    (hm : ∑ v : Fin N × Fin N, (N - (v.2 : ℕ)) * m v < ∑ v : Fin N × Fin N, (N - (v.1 : ℕ)) * m v) (z : Gm) : ψ (c τ m • z) = 0 := by sorry
