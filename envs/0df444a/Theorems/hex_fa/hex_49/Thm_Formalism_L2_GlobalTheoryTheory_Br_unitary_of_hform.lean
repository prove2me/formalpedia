-- Prove2me | Theorems.hex_fa.hex_49.Thm_Formalism_L2_GlobalTheoryTheory_Br_unitary_of_hform
-- name    : Formalism.L2.GlobalTheoryTheory.Br.unitary_of_hform
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:30:55.079938+00:00
-- url     : https://prove2.me/theorems/fa49119f-0685-54be-b0cf-d44bbf9b6c7c
-- title:
--   Br: unitary of hform
-- statement:
--   The Br construction uses the unitary of hform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ClassInjectiveOfDegree.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ClassInjectiveOfDegree.lean#L12-L17

import Definitions.hex_3e.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_InJSymRestrict
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapEstimateOfPartial
import Definitions.hex_3d.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassInjectiveOfDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain

theorem Formalism.L2.GlobalTheoryTheory.Br.unitary_of_hform {E : Type} [Field E] {n : ℕ} (σ : E →+* E) (J δ : Matrix (Fin n) (Fin n) E)
    (h : ∀ x y, hform σ J (δ *ᵥ x) (δ *ᵥ y) = hform σ J x y) : cT σ δ * J * δ = J := by sorry
