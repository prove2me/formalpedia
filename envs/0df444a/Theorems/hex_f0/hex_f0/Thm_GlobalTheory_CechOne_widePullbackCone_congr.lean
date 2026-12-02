-- Prove2me | Theorems.hex_f0.hex_f0.Thm_GlobalTheory_CechOne_widePullbackCone_congr
-- name    : GlobalTheory.CechOne.widePullbackCone_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T14:55:23.595186+00:00
-- url     : https://prove2.me/theorems/f0f0d771-9523-59a6-8ac8-a76c8da1ca76
-- title:
--   Cech One: wide Pullback Cone congr
-- statement:
--   The Cech One construction uses the wide Pullback Cone congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleTensorWidePullbackLimit.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleTensorWidePullbackLimit.lean#L10-L15

import Mathlib
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
import Definitions.hex_7e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsLimitWidePullback
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTensorWidePullbackLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC GlobalTheory.CechOne
noncomputable section
open GlobalTheory GlobalTheory.CechOne

theorem GlobalTheory.CechOne.widePullbackCone_congr {X Y W : Scheme.{0}} {n : ℕ} (f : Y ⟶ X) (b : W ⟶ X)
    (π π' : Fin n → (W ⟶ Y)) (h : ∀ i, π i ≫ f = b) (h' : ∀ i, π' i ≫ f = b) (e : π = π')
    (H : Nonempty (IsLimit (WidePullbackCone.mk (f := fun _ : Fin n => f) b π h))) :
    Nonempty (IsLimit (WidePullbackCone.mk (f := fun _ : Fin n => f) b π' h')) := by sorry
