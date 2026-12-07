-- Prove2me | Theorems.hex_e0.hex_56.Thm_GlobalTheory_ThK_Dbl_Box_polData_kfin
-- name    : GlobalTheory.ThK.Dbl.Box.polData_kfin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:17:50.197402+00:00
-- url     : https://prove2.me/theorems/e056bdb0-72b6-594d-9959-74bda1d76142
-- title:
--   Box: pol Data kfin
-- statement:
--   The Box construction uses the pol Data kfin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxSec.lean#L27-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxSec.lean#L27-L45

import Mathlib
import Definitions.hex_df.hex_a6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinC
import Definitions.hex_c5.hex_57.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SecLaw
import Definitions.hex_d4.hex_b7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ContinuousFlat
import Definitions.hex_8d.hex_ea.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxSec
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {κ β : Type} [Fintype κ] [Fintype β] {m n : ℕ}
variable {A : Spc F E m} {Y : Spc F E n} {B : Base F E}

theorem GlobalTheory.ThK.Dbl.Box.polData_kfin {a d : ℕ} {X : Spc F E a} {W : Spc F E d} {M : Model σ X W} (hM : M.IsGood B.ψ)
    {N : Submodule ℂ (((Fin a × Fin d) ⊕ (Fin a × Fin d) → AF F) → ℂ)}
    (h : ∀ g₁ ∈ SB _, ∀ g₂ ∈ SB _, ∀ f₁ ∈ M.Pol B.ψ B.emb, ∀ f₂ ∈ M.Pol B.ψ B.emb,
      boxFun (pureA F f₁ g₁) (star (pureA F f₂ g₂)) ∈ N) {Φ₁ Φ₂} (h1 : Φ₁ ∈ PolData B M) (h2 : Φ₂ ∈ PolData B M) :
    boxFun Φ₁ (star Φ₂) ∈ N := by sorry
