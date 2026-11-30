-- Prove2me | Theorems.hex_ee.hex_7d.Thm_UpperTheory_V_KH_l1_mapDomain_le_and_l1_faceD_single_le
-- name    : UpperTheory.V.KH.l1_mapDomain_le_and_l1_faceD_single_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:15:41.306292+00:00
-- url     : https://prove2.me/theorems/ee7d364c-de59-4795-acea-a3390caaaa17
-- title:
--   KH: l1 map Domain le and l1 face D single le
-- statement:
--   The KH construction uses the l1 map Domain le and l1 face D single le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/L1MapDomainLeAndL1FaceDSingleLe.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/L1MapDomainLeAndL1FaceDSingleLe.lean#L31-L43

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_9d.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_L1MapDomainLeAndL1FaceDSingleLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH

theorem UpperTheory.V.KH.l1_mapDomain_le_and_l1_faceD_single_le :
    (∀ (X Y : Type) (φ : X → Y) (f : X →₀ ℤ), l1 (Finsupp.mapDomain φ f) ≤ l1 f) ∧
    (∀ (Y X : Type) (k : ℕ) (face : Fin k → Y → X) (y : Y),
      l1 (faceD face (Finsupp.single y 1)) ≤ k) := by sorry
