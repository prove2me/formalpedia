-- Prove2me | Theorems.hex_fe.hex_21.Thm_GlobalTheory_GalStep_taylor_vec
-- name    : GlobalTheory.GalStep.taylor_vec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:17.986875+00:00
-- url     : https://prove2.me/theorems/fe21bae1-54dc-5ef2-9e89-3941fb50ace5
-- title:
--   Gal Step: taylor vec
-- statement:
--   The Gal Step construction uses the taylor vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EPowXiExtMemMan.lean#L87-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EPowXiExtMemMan.lean#L87-L111

import Mathlib
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_1b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensor
import Definitions.hex_19.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EPowXiExtMemMan
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.GalStep
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O]
variable {a : ℕ} [NeZero a] {e : ℕ} [NeZero e] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  {K : Type} [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  [CompleteSpace K] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.GalStep.taylor_vec (P : PhiMod O K l e a ι) (α : ℕ)
    (hdesc : ∀ (i : ℕ) (w : Vec K a ι), w ∈ P.Mext (invL l (S O K e)) →
      (fun τ j => descN K i (w τ j)) ∈ P.Mext (invL l (S O K e)))
    (hman : ∀ w ∈ P.Mext (invL l (S O K e)), E K l e ^ α • P.xiExt w ∈ P.Man)
    (σ : OD l O → OD l O) (ρ : (ι → OD l O) →+ (ι → OD l O)) (hρ : ∀ c y, ρ (c • y) = σ c • ρ y) (c : OD l O)
    (hor : ∀ d : P.D, ρ (YD t ϖ (E K l e ^ α • P.xi d)) = c • YD t ϖ (E K l e ^ α • P.xi d))
    (μ : ℕ → OD l O) (R : ℕ) (J : Ideal (OD l O))
    (hscal : ∀ f : ZMod a → K⟦X⟧, (∀ τ, f τ ∈ invL l (S O K e)) → σ (ϖ.iD t K (fun τ => hatR O (f τ))) -
      ∑ i ∈ Finset.range R, μ i * ϖ.iD t K (fun τ => hatR O (descN K i (f τ))) ∈ J)
    {w : Vec K a ι} (hw : w ∈ P.Mext (invL l (S O K e))) (j : ι) :
    ρ (YD t ϖ (E K l e ^ α • P.xiExt w)) j - c * ∑ i ∈ Finset.range R, μ i *
      YD t ϖ (E K l e ^ α • P.xiExt (fun τ k => descN K i (w τ k))) j ∈ J := by sorry
