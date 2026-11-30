-- Prove2me | Theorems.hex_ff.hex_48.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_map_scalar
-- name    : Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.map_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:52:50.795294+00:00
-- url     : https://prove2.me/theorems/ff48c5a4-ba95-5933-a38a-19f791dddd08
-- title:
--   Cyclotomic Twist Cohomology: map scalar
-- statement:
--   The Cyclotomic Twist Cohomology construction uses the map scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/SandwichCompositeOnH1.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/SandwichCompositeOnH1.lean#L17-L21

import Definitions.hex_92.hex_ed.Def_Formalism_WachLatticeTwists_SandwichH1Classes_PerturbationForEveryTwist
import Definitions.hex_c1.hex_0e.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_SandwichCompositeOnH1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial

theorem Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.map_scalar {ℓ : ℕ} [Fact ℓ.Prime] {OC : Type} [CommRing OC] [Algebra ℤ_[ℓ] OC] {r : ℕ}
    (e : OC ≃ₐ[ℤ_[ℓ]] OC) :
    (((ℓ : OC)) • (1 : Matrix (Fin r) (Fin r) OC)).map e = (ℓ : OC) • (1 : Matrix (Fin r) (Fin r) OC) := by sorry
