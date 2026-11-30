-- Prove2me | Theorems.hex_f4.hex_1d.Thm_Formalism_MainNotions_G_ColumnFamilies_mem_iSup_of_split
-- name    : Formalism.MainNotions.G.ColumnFamilies.mem_iSup_of_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:36:22.634435+00:00
-- url     : https://prove2.me/theorems/f41d63ce-4f0a-4781-b4b2-9e485e271af7
-- title:
--   Column Families: mem i Sup of split
-- statement:
--   The Column Families construction uses the mem i Sup of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L342-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L342-L371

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

theorem Formalism.MainNotions.G.ColumnFamilies.mem_iSup_of_split [DecidableEq κ] (pi : ∀ i, Set (Λ i)) (s : Finset κ) :
    ∀ (y : V) (q : ∀ i, Λ i), (∀ i, q i ∈ pi i) → (∀ i, y ∈ componentSum J i (pi i)) → (∀ i, i ∉ s → y ∈ J.W i (q i)) →
      y ∈ ⨆ q ∈ {q : ∀ i, Λ i | ∀ i, q i ∈ pi i}, ⨅ i, J.W i (q i) := by sorry
