-- Prove2me | Theorems.hex_fe.hex_4b.Thm_Formalism_MainNotions_G_ColumnFamilies_projector_product_commute
-- name    : Formalism.MainNotions.G.ColumnFamilies.projector_product_commute
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:42:17.228233+00:00
-- url     : https://prove2.me/theorems/fe4bb803-f86e-44ce-a8c6-c4b8f5c0d42e
-- title:
--   Column Families: projector product commute
-- statement:
--   The Column Families construction uses the projector product commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L74-L79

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

theorem Formalism.MainNotions.G.ColumnFamilies.projector_product_commute (lam : ∀ i, Λ i) (l : List κ) (j : κ) (c : Λ j) (x : V) :
    J.e j c (projectorProduct J lam l x) = projectorProduct J lam l (J.e j c x) := by sorry
