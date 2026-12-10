-- Prove2me | Theorems.hex_dd.hex_f1.Thm_Formalism_MainNotions_Proposition5Numerics_twistSub_X_MH
-- name    : Formalism.MainNotions.Proposition5Numerics.twistSub_X_MH
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T21:01:08.270045+00:00
-- url     : https://prove2.me/theorems/ddf1cfd0-e25d-5047-81b3-6176be1ad5c8
-- title:
--   Proposition5 Numerics: twist Sub X MH
-- statement:
--   The Proposition5 Numerics construction uses the twist Sub X MH property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MemSupportSumMonomial.lean#L83-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MemSupportSumMonomial.lean#L83-L94

import Definitions.hex_96.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValLamOfSubset
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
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
variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n)

theorem Formalism.MainNotions.Proposition5Numerics.twistSub_X_MH (v : ι × Fin n) : IsMH (twistSub (R := R) LL S j (X v)) (fun i => if v.1 = i then 1 else 0) := by sorry
