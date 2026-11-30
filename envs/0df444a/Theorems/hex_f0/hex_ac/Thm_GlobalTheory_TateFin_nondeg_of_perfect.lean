-- Prove2me | Theorems.hex_f0.hex_ac.Thm_GlobalTheory_TateFin_nondeg_of_perfect
-- name    : GlobalTheory.TateFin.nondeg_of_perfect
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:55:58.547866+00:00
-- url     : https://prove2.me/theorems/f0ac1743-0a48-51ce-8a33-8612033542fb
-- title:
--   Tate Fin: nondeg of perfect
-- statement:
--   The Tate Fin construction uses the nondeg of perfect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TatePairingLatticeQuotientsNondegenerate.lean#L42-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TatePairingLatticeQuotientsNondegenerate.lean#L42-L109

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_03.hex_42.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_Transport
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_f0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicProperties
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeQuotientsNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateFin
open GlobalTheory.TateTop GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift ReciprocityTheory.Gal ReciprocityTheory.Neutral.Bridge
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]

theorem GlobalTheory.TateFin.nondeg_of_perfect {q : ℕ} [NeZero q] (χ : G →* (ZMod q)ˣ) {X N : Type} [AddCommGroup X]
    [AddCommGroup N] [Module (ZMod q) X] [Module (ZMod q) N] [Finite X] [Finite N]
    [TopologicalSpace N] [DiscreteTopology N] (a : G → X → X)
    (rho : Representation (ZMod q) G N) (hrho : ContAction rho) (hD : DualityFor χ rho hrho)
    (β : X →ₗ[ZMod q] N →ₗ[ZMod q] ZMod q)
    (he : ∀ g x y, β (a g x) (rho g y) = (χ g : ZMod q) * β x y)
    (h1 : Function.Injective β) (h2 : Function.Injective β.flip) :
    (∀ c : G → X, IsLocallyConstant c → (∀ g h, c (g * h) = c g + a g (c h)) →
      (∀ c' : G → N, IsLocallyConstant c' → (∀ g h, c' (g * h) = c' g + rho g (c' h)) →
        ∃ b : G → ZMod q, IsLocallyConstant b ∧
          ∀ g h, β (c g) (rho g (c' h)) = (χ g : ZMod q) * b h - b (g * h) + b g) →
      ∃ x, ∀ g, c g = a g x - x) ∧
    (∀ c' : G → N, IsLocallyConstant c' → (∀ g h, c' (g * h) = c' g + rho g (c' h)) →
      (∀ c : G → X, IsLocallyConstant c → (∀ g h, c (g * h) = c g + a g (c h)) →
        ∃ b : G → ZMod q, IsLocallyConstant b ∧
          ∀ g h, β (c g) (rho g (c' h)) = (χ g : ZMod q) * b h - b (g * h) + b g) →
      ∃ y, ∀ g, c' g = rho g y - y) := by sorry
