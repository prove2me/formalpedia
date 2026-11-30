-- Prove2me | Theorems.hex_ed.hex_4e.Thm_GlobalTheory_PBFc_vertS_vface
-- name    : GlobalTheory.PBFc.vertS_vface
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T23:05:45.88806+00:00
-- url     : https://prove2.me/theorems/ed4e64d8-a45b-57a1-b89d-eae5cb1dc9fb
-- title:
--   PBFc: vert S vface
-- statement:
--   The PBFc construction uses the vert S vface property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrossProductTwistedLeibnizRule.lean#L192-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrossProductTwistedLeibnizRule.lean#L192-L195

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_a7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossProductTwistedLeibnizRule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
noncomputable section
open GlobalTheory GlobalTheory.PBFc
variable {R : Type} [CommRing R]
variable {E : Spc} {N : ℕ} (V : E ⟶ ofCat (glCat N)) {B : Spc} (ℓ : twX E V ⟶ (Functor.const SimplexCategoryᵒᵖ).obj B)

theorem GlobalTheory.PBFc.vertS_vface {a b : ℕ} {U : Scheme.{0}} (y : BSx (twX E V) a (b + 1) U) (j : Fin (b + 2)) :
    vertS V ℓ (y.vface j) = (vertS V ℓ y).face j := by sorry
