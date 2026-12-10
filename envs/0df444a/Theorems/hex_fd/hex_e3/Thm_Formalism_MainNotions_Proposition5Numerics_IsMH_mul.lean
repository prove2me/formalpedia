-- Prove2me | Theorems.hex_fd.hex_e3.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_mul
-- name    : Formalism.MainNotions.Proposition5Numerics.IsMH.mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T20:42:54.557704+00:00
-- url     : https://prove2.me/theorems/fde3ffee-6233-54b9-ba84-28d988d16ef1
-- title:
--   Is MH: mul
-- statement:
--   The Is MH construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MemSupportSumMonomial.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MemSupportSumMonomial.lean#L53-L57

import Definitions.hex_96.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValLamOfSubset
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul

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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {A : Type*} [CommRing A] {ι : Type*} {n : ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.IsMH.mul {P Q : MvPolynomial (ι × Fin n) A} {δ ε : ι → ℕ} (hP : IsMH P δ) (hQ : IsMH Q ε) :
    IsMH (P * Q) (fun i => δ i + ε i) := by sorry
