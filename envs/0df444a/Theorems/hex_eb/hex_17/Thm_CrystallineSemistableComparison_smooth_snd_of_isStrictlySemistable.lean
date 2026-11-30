-- Prove2me | Theorems.hex_eb.hex_17.Thm_CrystallineSemistableComparison_smooth_snd_of_isStrictlySemistable
-- name    : CrystallineSemistableComparison.smooth_snd_of_isStrictlySemistable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:56:35.267681+00:00
-- url     : https://prove2.me/theorems/eb172500-7bfd-5422-8133-02599fc8a458
-- title:
--   Crystalline Semistable Comparison: smooth snd of is Strictly Semistable
-- statement:
--   The Crystalline Semistable Comparison construction uses the smooth snd of is Strictly Semistable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/SmoothSndOfIsStrictlySemistable.lean#L12-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/SmoothSndOfIsStrictlySemistable.lean#L12-L69

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
import Definitions.hex_a7.hex_14.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableModel
import Definitions.hex_f4.hex_36.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_SmoothSndOfIsStrictlySemistable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open CrystallineSemistableComparison
set_option maxHeartbeats 1000000

theorem CrystallineSemistableComparison.smooth_snd_of_isStrictlySemistable {O K : Type} [CommRing O] [CommRing K] [Algebra O K] (ϖ : O)
    [IsLocalization.Away ϖ K] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of O))
    (hss : GlobalTheory.Et.IsStrictlySemistable ϖ p)
    (hsm : ∀ m r : ℕ, 1 ≤ r → r ≤ m →
      (IsLocalization.Away.map K (Localization.Away (algebraMap O (GlobalTheory.Et.ssModel O ϖ m r) ϖ))
        (algebraMap O (GlobalTheory.Et.ssModel O ϖ m r)) ϖ).Smooth) :
    Smooth (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap O K)))) := by sorry
