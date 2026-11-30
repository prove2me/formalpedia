-- Prove2me | Theorems.hex_ed.hex_83.Thm_GlobalTheory_KummerAlg_away_finite_projective
-- name    : GlobalTheory.KummerAlg.away_finite_projective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:29:38.444474+00:00
-- url     : https://prove2.me/theorems/ed83c6f0-47ed-4bf2-812a-060e21fb5d8d
-- title:
--   Kummer Alg: away finite projective
-- statement:
--   The Kummer Alg construction uses the away finite projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraFiniteProjectiveFaithfullyFlat.lean#L186-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraFiniteProjectiveFaithfullyFlat.lean#L186-L197

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_39.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraFiniteProjectiveFaithfullyFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KummerAlg
open MvPolynomial
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {q : ℕ}

theorem GlobalTheory.KummerAlg.away_finite_projective [Module.Invertible B L]
    (φ : MultilinearMap B (fun _ : Fin (q + 1) => L) B) (e : L) :
    Module.Finite (Localization.Away (φ (fun _ => e))) (Localization.Away (φ (fun _ => e)) ⊗[B] Alg φ) ∧
    Module.Projective (Localization.Away (φ (fun _ => e))) (Localization.Away (φ (fun _ => e)) ⊗[B] Alg φ) := by sorry
