-- Prove2me | Theorems.hex_f2.hex_6c.Thm_Formalism_IndefR_Eqv_setIntegral_add_right_periodic
-- name    : Formalism.IndefR.Eqv.setIntegral_add_right_periodic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:05:32.700752+00:00
-- url     : https://prove2.me/theorems/f26cc630-ee89-508a-956f-0044d256c198
-- title:
--   Eqv: set Integral add right periodic
-- statement:
--   The Eqv construction uses the set Integral add right periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/RedLem.lean#L216-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/RedLem.lean#L216-L236

import Definitions.hex_0f.hex_b1.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedTheta
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_a0.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedLem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Eqv.setIntegral_add_right_periodic {m n : ℕ} (μ : Measure (Mx D m n)) [μ.IsAddHaarMeasure]
    {𝓕 : Set (Mx D m n)} (h𝓕 : IsAddFundamentalDomain (ratMx D m n) 𝓕 μ) (g : Mx D m n → ℂ)
    (hg : ∀ (γ : ratMx D m n) x, g (γ +ᵥ x) = g x) (a : Mx D m n) :
    ∫ x in 𝓕, g (x + a) ∂μ = ∫ x in 𝓕, g x ∂μ := by sorry
