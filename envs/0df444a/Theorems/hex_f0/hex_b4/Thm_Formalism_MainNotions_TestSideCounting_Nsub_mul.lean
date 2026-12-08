-- Prove2me | Theorems.hex_f0.hex_b4.Thm_Formalism_MainNotions_TestSideCounting_Nsub_mul
-- name    : Formalism.MainNotions.TestSideCounting.Nsub_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:08:38.594538+00:00
-- url     : https://prove2.me/theorems/f0b45126-98c9-5e4a-8bc7-a307e0d78b4c
-- title:
--   Test Side Counting: Nsub mul
-- statement:
--   The Test Side Counting construction uses the Nsub mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/NormalDegreeZeroMul.lean#L172-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/NormalDegreeZeroMul.lean#L172-L203

import Definitions.hex_26.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormDegUniv
import Definitions.hex_0f.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstSPtrue
import Definitions.hex_2d.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormalDegreeZeroMul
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.L2.G.Model (Lin)
variable (p n' : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p n') O] (w : O) (r : ℕ) {k : ℕ}
  (g : Matrix (Fin k) (Fin k) (WF p n'))
variable {g}

theorem Formalism.MainNotions.TestSideCounting.Nsub_mul (hw : algebraMap O (KK O) w ≠ 0) (hg : IsGLW g) (s : Fin n') :
    Nsub p n' O w r g s * NsubInv p n' O w r g s = 1 := by sorry
