-- Prove2me | Theorems.hex_fa.hex_35.Thm_GlobalTheory_BasicOpenLocalExtension_exists_local_ext
-- name    : GlobalTheory.BasicOpenLocalExtension.exists_local_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:32:54.62308+00:00
-- url     : https://prove2.me/theorems/fa359116-33d6-5e8e-bfc8-a2691c167271
-- title:
--   Basic Open Local Extension: exists local ext
-- statement:
--   The Basic Open Local Extension construction uses the exists local ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L57-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L57-L73

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension

theorem GlobalTheory.BasicOpenLocalExtension.exists_local_ext {T X Y : Scheme.{0}} (j : T ⟶ Y) (g : T ⟶ X) (V : Y.Opens) (U : X.Opens)
    (hU : IsAffineOpen U) (e : j ⁻¹ᵁ V ≤ g ⁻¹ᵁ U) (hj : Function.Injective (j.app V))
    (H : ∀ a : Γ(X, U), ∃ b : Γ(Y, V), j.app V b = g.appLE U (j ⁻¹ᵁ V) e a) :
    ∃ h : V.toScheme ⟶ X, j ∣_ V ≫ h = (j ⁻¹ᵁ V).ι ≫ g := by sorry
