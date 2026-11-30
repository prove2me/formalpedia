-- Prove2me | Theorems.hex_e7.hex_86.Thm_PositivityTheory_HtPt_Gh_exists_int_proj
-- name    : PositivityTheory.HtPt.Gh.exists_int_proj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:25:28.238884+00:00
-- url     : https://prove2.me/theorems/e78685b1-2a73-5ff5-a736-8caf61497ba8
-- title:
--   Gh: exists int proj
-- statement:
--   The Gh construction uses the exists int proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GhModelAlg.lean#L27-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GhModelAlg.lean#L27-L59

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_cb.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GhModelAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gh
open Module NumberField GlobalTheory.CompanionTheory.Ar

theorem PositivityTheory.HtPt.Gh.exists_int_proj (E : Type) [Field E] [NumberField E] :
    ∃ (m : ℤ) (a : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → 𝓞 E), m ≠ 0 ∧
      ∀ (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V] (ρ : 𝓞 E →+* Module.End K V)
        (χ : 𝓞 E →+* K),
        (∀ x, ∑ k, χ (a k) • ρ (RingOfIntegers.basis E k) x ∈ GlobalTheory.CompanionTheory.Ar.eigSp ρ χ) ∧
        ∀ x ∈ GlobalTheory.CompanionTheory.Ar.eigSp ρ χ, ∑ k, χ (a k) • ρ (RingOfIntegers.basis E k) x = (m : K) • x := by sorry
