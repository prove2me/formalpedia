-- Prove2me | Theorems.hex_e1.hex_20.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_Step2I_first_component_sum_eq
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2I.first_component_sum_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:35:16.026318+00:00
-- url     : https://prove2.me/theorems/e1203ade-6671-4a9a-83e5-13ec25bcce01
-- title:
--   Step2 I: first component sum eq
-- statement:
--   The Step2 I construction uses the first component sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GammaSubCocycleComponent.lean#L100-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GammaSubCocycleComponent.lean#L100-L134

import Definitions.hex_42.hex_9a.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantLetterIdempotentOfFixed
import Definitions.hex_ab.hex_fd.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSubCocycleComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2I
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2L
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (s₁ σ : ℕ) (yv zv : W.DD T)
  (ms t : ZMod n → W.DD T)
variable {W T s₁ σ yv zv}

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2I.first_component_sum_eq [NeZero n] (hn : Even n) (d : ℕ) :
    ((PD.p : ℕ) : O) ^ (s₁ + σ) • yv +
        (W.φD T (liftCorrectionSum W T s₁ σ yv ms t d) - liftCorrectionSum W T s₁ σ yv ms t d) =
      ∑ c ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.evens n d, frobeniusSquareDefectOfLiftCorrection W T s₁ σ yv ms t c := by sorry
