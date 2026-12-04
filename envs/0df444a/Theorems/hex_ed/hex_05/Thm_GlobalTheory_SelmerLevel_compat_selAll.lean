-- Prove2me | Theorems.hex_ed.hex_05.Thm_GlobalTheory_SelmerLevel_compat_selAll
-- name    : GlobalTheory.SelmerLevel.compat_selAll
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:44:38.81663+00:00
-- url     : https://prove2.me/theorems/ed05656c-e218-5931-a1f9-8eca30478284
-- title:
--   Selmer Level: compat sel All
-- statement:
--   The Selmer Level construction uses the compat sel All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompatibleCoboundaries.lean#L382-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompatibleCoboundaries.lean#L382-L401

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_72.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompatibleCoboundaries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerLevel
open Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.GaloisCohomology

theorem GlobalTheory.SelmerLevel.compat_selAll {O O' : Type} [CommRing O] [CommRing O'] [Algebra O O'] {ι : Type} [Fintype ι]
    {b : Module.Basis ι O O'} {A A' : Type} [AddCommGroup A] [Module O A] [AddCommGroup A']
    [Module O' A'] (S : Comp b A A') [TopologicalSpace A] [DiscreteTopology A]
    [IsTopologicalAddGroup A] [ContinuousConstSMul O A] [TopologicalSpace A'] [DiscreteTopology A']
    [IsTopologicalAddGroup A'] [ContinuousConstSMul O' A'] {F Ω : Type} [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] {ρ : Representation O (G F Ω) A} {ρ' : Representation O' (G F Ω) A'}
    (he : ∀ a g m, S.p a (ρ' g m) = ρ g (S.p a m)) (P : Places F Ω) (l : ℕ)
    (T : Set (HeightOneSpectrum (𝓞 F)))
    (L : ∀ v, Submodule O (H1 (ρ.comp (Dec (F := F) (P.1 v)).subtype)))
    (L' : ∀ v, Submodule O' (H1 (ρ'.comp (Dec (F := F) (P.1 v)).subtype)))
    (hL : ∀ v, ((l : ℕ) : 𝓞 F) ∈ v.asIdeal →
      (S.h1 (ρ := ρ.comp (Dec (F := F) (P.1 v)).subtype) (ρ' := ρ'.comp (Dec (F := F) (P.1 v)).subtype)
        (fun a g m => he a _ m)).Compat (L v) (L' v)) :
    (S.h1 he).Compat (SelAll ρ P (bkCond ρ P l T L)) (SelAll ρ' P (bkCond ρ' P l T L')) := by sorry
