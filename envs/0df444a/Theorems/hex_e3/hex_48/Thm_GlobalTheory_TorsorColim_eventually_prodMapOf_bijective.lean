-- Prove2me | Theorems.hex_e3.hex_48.Thm_GlobalTheory_TorsorColim_eventually_prodMapOf_bijective
-- name    : GlobalTheory.TorsorColim.eventually_prodMapOf_bijective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:39:10.317673+00:00
-- url     : https://prove2.me/theorems/e34809b5-a793-5ca3-b424-d0b5bc16870d
-- title:
--   Torsor Colim: eventually prod Map Of bijective
-- statement:
--   The Torsor Colim construction uses the eventually prod Map Of bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyZmodTorsorGaloisProductMapBijectiveCol.lean#L60-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyZmodTorsorGaloisProductMapBijectiveCol.lean#L60-L81

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_5b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveBaseChangeDescendsFilteredColimitStatement
import Definitions.hex_d6.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyZmodTorsorGaloisProductMapBijectiveCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
open GlobalTheory GlobalTheory.TorsorColim

theorem GlobalTheory.TorsorColim.eventually_prodMapOf_bijective : ∀ (J : Type) [SmallCategory J] [IsFiltered J] (F : J ⥤ CommRingCat.{0}) (c : Cocone F),
    IsColimit c → ∀ (q : ℕ), 0 < q → ∀ (j : J) (A : Type) [CommRing A] [Algebra (F.obj j) A]
    [Algebra.FinitePresentation (F.obj j) A] (actA : Multiplicative (ZMod q) →* (A ≃ₐ[F.obj j] A)),
    (letI : Algebra (F.obj j) c.pt := (c.ι.app j).hom.toAlgebra;
      GlobalTheory.LocAcyc.IsZModTorsor c.pt (c.pt ⊗[F.obj j] A) q (GlobalTheory.TorsorColim.bcAct c.pt actA)) →
    ∃ (k₀ : J) (f₀ : j ⟶ k₀), ∀ (k : J) (f : k₀ ⟶ k),
      letI : Algebra (F.obj j) (F.obj k) := (F.map (f₀ ≫ f)).hom.toAlgebra;
      Function.Bijective (GlobalTheory.TorsorColim.prodMapOf (F.obj k) (F.obj k ⊗[F.obj j] A) q
        (GlobalTheory.TorsorColim.bcAct (F.obj k) actA)) := by sorry
