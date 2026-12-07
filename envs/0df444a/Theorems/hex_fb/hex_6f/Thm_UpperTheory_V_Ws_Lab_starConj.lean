-- Prove2me | Theorems.hex_fb.hex_6f.Thm_UpperTheory_V_Ws_Lab_starConj
-- name    : UpperTheory.V.Ws.Lab.starConj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:14:10.887785+00:00
-- url     : https://prove2.me/theorems/fb6fa484-1742-5550-b76f-53e2b8af36cc
-- title:
--   Lab: star Conj
-- statement:
--   The Lab construction uses the star Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FlagsAndDiagonals/StarConj.lean#L128-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FlagsAndDiagonals/StarConj.lean#L128-L173

import Definitions.hex_b6.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_WMConjDiagonal
import Definitions.hex_c4.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_StarConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory.V.Ws.Lab

theorem UpperTheory.V.Ws.Lab.starConj :
    ∀ (K : Type) [Field K] (Γ : Type) [Group Γ] (r r' : Γ →* M4 K) (m : M4 K), IsGSp 1 m → (∀ g, r' g = adj m * r g * m) →
      ((∀ g, Par (r g)) → Par m) → Star r → StarE r' := by sorry
