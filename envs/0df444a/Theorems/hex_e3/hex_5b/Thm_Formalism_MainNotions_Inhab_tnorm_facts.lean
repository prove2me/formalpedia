-- Prove2me | Theorems.hex_e3.hex_5b.Thm_Formalism_MainNotions_Inhab_tnorm_facts
-- name    : Formalism.MainNotions.Inhab.tnorm_facts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:50:51.341483+00:00
-- url     : https://prove2.me/theorems/e35bdddb-c23b-548d-8d25-dc4a2e3a25b1
-- title:
--   Inhab: tnorm facts
-- statement:
--   The Inhab construction uses the tnorm facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L88-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L88-L109

import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise

theorem Formalism.MainNotions.Inhab.tnorm_facts {R : Ranks} (H : Host R) {T : ℕ} (hp : T.Prime) (h : TNorm H T) :
    T ≡ 1 [MOD H.QS * H.q * H.d * (H.g 0 * H.g 1) ^ 2] ∧ H.cls T = .splitK ∧
      T ≠ 2 ∧ T ≠ H.q ∧ T ≠ H.d ∧ (∀ i, T ≠ H.g i) ∧
      (placesOver H.E T).ncard = Module.finrank ℚ H.E := by sorry
