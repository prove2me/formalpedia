-- Prove2me | Theorems.hex_ea.hex_53.Thm_Formalism_MainNotions_G_GLWeightTheory_frame_change_preserves_multidegree
-- name    : Formalism.MainNotions.G.GLWeightTheory.frame_change_preserves_multidegree
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:39:37.413572+00:00
-- url     : https://prove2.me/theorems/ea5354db-48a4-4853-8f77-d1ae057ad7eb
-- title:
--   GLWeight Theory: frame change preserves multidegree
-- statement:
--   The GLWeight Theory construction uses the frame change preserves multidegree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FrameChangePreservesMultidegree.lean#L111-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FrameChangePreservesMultidegree.lean#L111-L121

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
import Definitions.hex_26.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FrameChangePreservesMultidegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.frame_change_preserves_multidegree {R : Type} [CommRing R] {ι : Type} [Fintype ι] {r : ℕ} (LL : Letters ι) (S : Set ι)
    {k1 : Type} [CommRing k1] (j : R →+* k1) (g0 g0inv : Matrix (Fin r) (Fin r) k1) (d : ι → ℕ)
    (G : MvPolynomial (ι × Fin r) R) (hG : G ∈ Pol R r d) :
    ∀ m ∈ (eBeta LL S j g0 g0inv G).support, ∀ i, multideg m i = d i := by sorry
