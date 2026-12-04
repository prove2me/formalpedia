-- Prove2me | Theorems.hex_f4.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_reesDegFam_reesIncFam
-- name    : GroundTheory.Arith.SchemeCoh.reesDegFam_reesIncFam
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:58:35.837484+00:00
-- url     : https://prove2.me/theorems/f43b2df0-b232-5c1b-bf51-4052bd644d79
-- title:
--   Scheme Coh: rees Deg Fam rees Inc Fam
-- statement:
--   The Scheme Coh construction uses the rees Deg Fam rees Inc Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalCechLemmas.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalCechLemmas.lean#L31-L36

import Mathlib
import Definitions.hex_b2.hex_17.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalDegreeCech
import Definitions.hex_18.hex_80.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCechLemmas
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules} [F.IsQuasicoherent] (hF : IsCoherent F)
  {ι : Type u} (𝔘 : ι → X.Opens)
  (hU : ∀ (m : ℕ) (t : Fin (m + 1) → ι), IsAffineOpen (⨅ a, 𝔘 (t a))) (p : ℕ)
set_option maxHeartbeats 2000000

theorem GroundTheory.Arith.SchemeCoh.reesDegFam_reesIncFam (n : ℕ) (x : cechH (modulesAb (idealPow I F n)).obj 𝔘 p) :
    (reesDegFam I hF 𝔘 hU n).cechH p ((reesIncFam I hF 𝔘 hU n).cechH p x) = x := by sorry
