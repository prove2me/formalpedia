-- Prove2me | Theorems.hex_e5.hex_93.Thm_Formalism_MainNotions_G_ColumnFamilies_mem_component_sum_iff
-- name    : Formalism.MainNotions.G.ColumnFamilies.mem_component_sum_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:05:30.509523+00:00
-- url     : https://prove2.me/theorems/e593f95e-b2b6-4cf4-b352-ca668bf980e2
-- title:
--   Column Families: mem component sum iff
-- statement:
--   The Column Families construction uses the mem component sum iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L46-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L46-L46

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G.Joints
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {κ : Type} {Λ : κ → Type} {X : Type}
  (J : JointData K V κ Λ X)

theorem Formalism.MainNotions.G.ColumnFamilies.mem_component_sum_iff (i : κ) (pi : Set (Λ i)) (x : V) : x ∈ componentSum J i pi ↔ ∀ a, a ∉ pi → J.e i a x = 0 := by sorry
