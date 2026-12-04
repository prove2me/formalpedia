-- Prove2me | Theorems.hex_f3.hex_a2.Thm_GroundTheory_Arith_SchemeCoh_quotPowMap_splitSection
-- name    : GroundTheory.Arith.SchemeCoh.quotPowMap_splitSection
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:54:25.643694+00:00
-- url     : https://prove2.me/theorems/f3a297bf-29a4-584f-bbff-6e060ef24e32
-- title:
--   Scheme Coh: quot Pow Map split Section
-- statement:
--   The Scheme Coh construction uses the quot Pow Map split Section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ZariskiSplit.lean#L76-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ZariskiSplit.lean#L76-L84

import Mathlib
import Definitions.hex_f8.hex_e8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiLocal
import Definitions.hex_c1.hex_57.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits IsLocalRing MonoidalCategory
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] {X : Scheme.{u}}
  [X.Over (Spec (.of A))]
variable {W₁ W₂ : X.Opens} (hcov : W₁ ⊔ W₂ = ⊤)
  (hdisj : Disjoint ((W₁ ⊓ W₂ : X.Opens) : Set X) (closedFibre (A := A) X))

theorem GroundTheory.Arith.SchemeCoh.quotPowMap_splitSection (n : ℕ) :
    (quotPowMap (maximalIdeal A) (𝟙_ X.Modules) n).app ⊤ (splitSection A hcov hdisj (n + 1)) =
      splitSection A hcov hdisj n := by sorry
