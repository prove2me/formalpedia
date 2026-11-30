-- Prove2me | Theorems.hex_f7.hex_ef.Thm_UpperTheory_V_AlgebraTools_hkFaith
-- name    : UpperTheory.V.AlgebraTools.hkFaith
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:17:12.674673+00:00
-- url     : https://prove2.me/theorems/f7ef36ad-5ee8-4317-acdc-80d7dc173af4
-- title:
--   Algebra Tools: hk Faith
-- statement:
--   The Algebra Tools construction uses the hk Faith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HkFaith.lean#L13-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HkFaith.lean#L13-L73

import Definitions.hex_d0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDefs
import Definitions.hex_01.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_SwapOne
import Definitions.hex_80.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDedekind
import Definitions.hex_ab.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkFaith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Equiv UpperTheory.V.AlgebraTools.Hk

theorem UpperTheory.V.AlgebraTools.hkFaith :
    ∀ (R : Type) [CommRing R] [IsDomain R] (n : ℕ) (q : R) (H : Type) [Ring H] [Algebra R H] (b : Bern n q H), b.Faithful → ∀ c : Perm (Fin n) → MvPolynomial (Fin n) R,
      (∀ x : MvPolynomial (Fin n) R, (∑ u, b.th (c u) * b.T u) * b.th x * b.one = 0) → c = 0 := by sorry
