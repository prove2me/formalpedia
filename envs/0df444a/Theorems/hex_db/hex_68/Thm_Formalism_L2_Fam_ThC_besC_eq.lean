-- Prove2me | Theorems.hex_db.hex_68.Thm_Formalism_L2_Fam_ThC_besC_eq
-- name    : Formalism.L2.Fam.ThC.besC_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:13:17.104484+00:00
-- url     : https://prove2.me/theorems/db683494-ac78-577c-9fa0-c496ac1da671
-- title:
--   Th C: bes C eq
-- statement:
--   The Th C construction uses the bes C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L291-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L291-L315

import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Definitions.hex_7e.hex_71.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}

theorem Formalism.L2.Fam.ThC.besC_eq (G : FormGaps D) (P : PerGaps ψ) (petF : HSp D → ℝ) (d : BesDat A B ι) (hA : A.SigOK)
    (hι : HSpace.IsIsomEmb A B ι) (μ : Measure (GA D A)) (𝓕 : Set (GA D A)) (hp : IsVolPair D A μ 𝓕)
    (p : Measure (NFlag B d.e) × Set (NFlag B d.e)) (hN : NPair d p) (s : GA D A → GA D B)
    (hs : ∀ h, EmbRel B A ι (s h) h) (φ : afC D A) (F : cuspC D B) (hφ : IsAniso A ∨ φ ∈ cuspC D A) :
    besC ψ petF d φ F = (petCOf D petF (petRC D) A : ℂ) *
      ∫ h in 𝓕, ∫ n in p.2, star (φ.1 h) * F.1.1 ((n : GA D B) * s h * (d.y : GA D B)) *
        star (besChar ψ d (n : GA D B)) ∂p.1 ∂μ := by sorry
