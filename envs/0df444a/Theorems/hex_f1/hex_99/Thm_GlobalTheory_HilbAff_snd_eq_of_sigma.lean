-- Prove2me | Theorems.hex_f1.hex_99.Thm_GlobalTheory_HilbAff_snd_eq_of_sigma
-- name    : GlobalTheory.HilbAff.snd_eq_of_sigma
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:14:25.531683+00:00
-- url     : https://prove2.me/theorems/f199c7fb-99da-5248-83ac-dae0ce0a19ed
-- title:
--   Hilb Aff: snd eq of sigma
-- statement:
--   The Hilb Aff construction uses the snd eq of sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSchemeFunctorIsSheafZariski.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSchemeFunctorIsSheafZariski.lean#L29-L44

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafComapEqOfOpenCoverStatement
import Definitions.hex_a6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafDataExtOfOpenCoverStatement
import Definitions.hex_8a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteFlatRankClosedSubschemeOfOpenCoverStatement
import Definitions.hex_ea.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSchemeFunctorIsSheafZariski
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
open GlobalTheory GlobalTheory.HilbAff

theorem GlobalTheory.HilbAff.snd_eq_of_sigma {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {r : ℕ} {T : Scheme.{0}}
    {g₀ g₁ : T ⟶ Spec (CommRingCat.of A)}
    {I₀ : (pullback (str A B) g₀).IdealSheafData} {I₁ : (pullback (str A B) g₁).IdealSheafData}
    {h₀ : Good A B r g₀ I₀} {h₁ : Good A B r g₁ I₁}
    (e : (⟨g₀, ⟨I₀, h₀⟩⟩ : Σ g : T ⟶ Spec (CommRingCat.of A),
      {I : (pullback (str A B) g).IdealSheafData // Good A B r g I}) = ⟨g₁, ⟨I₁, h₁⟩⟩) :
    ∃ h : g₀ = g₁, I₀ = I₁.comap (pullback.map _ _ _ _ (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [h])) := by sorry
