-- Prove2me | Theorems.hex_df.hex_5d.Thm_GlobalTheory_TensorDevissage_of_fg
-- name    : GlobalTheory.TensorDevissage.of_fg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:23:37.325712+00:00
-- url     : https://prove2.me/theorems/df5dce97-eb5a-5eb9-af16-e470352ec4de
-- title:
--   Tensor Devissage: of fg
-- statement:
--   The Tensor Devissage construction uses the of fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorRationalInjectivity.lean#L161-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorRationalInjectivity.lean#L161-L194

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_af.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRationalInjectivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.TensorDevissage
variable {A : Type} [CommRing A] {I : Type} {B : I → Type} [∀ i, CommRing (B i)]
variable (φ : ∀ i, A →+* B i)

theorem GlobalTheory.TensorDevissage.of_fg [Module.Flat ℤ A] [∀ i, Module.Flat ℤ (B i)] (hZ : JointInj φ ℤ)
    (hP : ∀ p : ℕ, p.Prime → JointInj φ (ZMod p)) :
    ∀ (n : ℕ) (L : Type) [AddCommGroup L] (s : Finset L), s.card ≤ n →
      Submodule.span ℤ (s : Set L) = ⊤ → JointInj φ L := by sorry
