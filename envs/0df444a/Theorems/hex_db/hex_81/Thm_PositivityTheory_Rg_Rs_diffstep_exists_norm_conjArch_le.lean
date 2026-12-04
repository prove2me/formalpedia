-- Prove2me | Theorems.hex_db.hex_81.Thm_PositivityTheory_Rg_Rs_diffstep_exists_norm_conjArch_le
-- name    : PositivityTheory.Rg.Rs.diffstep.exists_norm_conjArch_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:40:01.300761+00:00
-- url     : https://prove2.me/theorems/db81f468-54e2-5eeb-a7bd-74554e9db830
-- title:
--   diffstep: exists norm conj Arch le
-- statement:
--   The diffstep construction uses the exists norm conj Arch le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConjugationDifferences/ExistsNormConjArchLe.lean#L30-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConjugationDifferences/ExistsNormConjArchLe.lean#L30-L71

import Mathlib
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_59.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConjugationDifferences_ExistsNormConjArchLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Pointwise
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
  GroundTheory.Automorphic.CuspidalSpectrum
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.diffstep
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem PositivityTheory.Rg.Rs.diffstep.exists_norm_conjArch_le {ω Q : Set (AdelicGLn.AdelicGL K n)} (hω : IsCompact ω)
    (hωB : ω ⊆ ((adelicBorel : Subgroup (AdelicGLn.AdelicGL K n)) : Set (AdelicGLn.AdelicGL K n)))
    (hQ : IsCompact Q) {t : ℝ} (ht : 0 < t) {r : ℕ} (hr : 0 < r) (hrn : r < n)
    {𝒮 : Set (InfiniteAdeleRing K)} (h𝒮 : IsCompact 𝒮) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ ω, ∀ (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i),
      (∀ i j : Fin n, (j : ℕ) = i + 1 → t * ρ j ≤ ρ i) →
      ∀ q ∈ Q, ∀ P : UPos n r → 𝔸[K], (∀ p, (P p).2 = 0) → (∀ p, (P p).1 ∈ 𝒮) →
        ‖conjArch K n (b * diagUnits n (fun i => posIdele (ρ i) (hρ i)) * q) P‖ ≤
          C * (ρ ⟨r, hrn⟩ / ρ ⟨r - 1, by omega⟩) := by sorry
