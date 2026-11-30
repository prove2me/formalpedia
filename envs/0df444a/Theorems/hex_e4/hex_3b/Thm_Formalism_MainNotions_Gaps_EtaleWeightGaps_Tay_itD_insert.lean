-- Prove2me | Theorems.hex_e4.hex_3b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Tay_itD_insert
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.itD_insert
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:03:28.542801+00:00
-- url     : https://prove2.me/theorems/e43b501f-a1ff-45af-925f-aedc6782264b
-- title:
--   Tay: it D insert
-- statement:
--   The Tay construction uses the it D insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L380-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L380-L386

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay
open MvPowerSeries Finset.HasAntidiagonal
variable {σ : Type*} {A : Type*} [CommRing A]
variable {τ : A →+* MvPowerSeries σ A}
variable (R : Type*) [CommRing R] [Algebra R A]

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.itD_insert [DecidableEq σ] (hi : ∀ p x, IterAt τ p x) (hR : ∀ r : R, IsCst τ (algebraMap R A r))
    {s : Finset σ} {a : σ} (ha : a ∉ s) (β : σ →₀ ℕ) :
    itD R hi hR (insert a s) β = hs R τ hR (Finsupp.single a 1) ^ β a * itD R hi hR s β := by sorry
