-- Prove2me | Theorems.hex_e3.hex_8c.Thm_Formalism_MainNotions_NormalSetCounting_ee_pres
-- name    : Formalism.MainNotions.NormalSetCounting.ee_pres
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:30:12.17248+00:00
-- url     : https://prove2.me/theorems/e38c947d-94fe-557a-adb3-7391104099b9
-- title:
--   Normal Set Counting: ee pres
-- statement:
--   The Normal Set Counting construction uses the ee pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolynomialLevels/MemSpanList.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolynomialLevels/MemSpanList.lean#L16-L27

import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
import Definitions.hex_48.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_MemSpanList
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.G Formalism.MainNotions.TestSideWords
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (E : ι → GLOps n K V) (ee : ι → (Fin n → ℤ) → Module.End K V)

theorem Formalism.MainNotions.NormalSetCounting.ee_pres (hee : ∀ i mu, IsIsoProj (E i) mu (ee i mu))
    (hdec : ∀ i (G : V), ∃ T : Finset (Fin n → ℤ), G = ∑ mu ∈ T, ee i mu G ∧ ∀ mu, ee i mu G ∈ isoSub (E i) mu)
    (hcomm : ∀ i i' mu mu', ee i mu * ee i' mu' = ee i' mu' * ee i mu)
    (i i' : ι) (mu nu : Fin n → ℤ) (x : V) (hx : x ∈ isoSub (E i') nu) : ee i mu x ∈ isoSub (E i') nu := by sorry
