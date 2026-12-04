-- Prove2me | Theorems.hex_e3.hex_64.Thm_GlobalTheory_PlaneSU_eq_emb_of_fix
-- name    : GlobalTheory.PlaneSU.eq_emb_of_fix
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:44:00.689249+00:00
-- url     : https://prove2.me/theorems/e3646ce4-b5bb-503e-a72f-26cb1475d9ab
-- title:
--   Plane SU: eq emb of fix
-- statement:
--   The Plane SU construction uses the eq emb of fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFixingKernelEqOneAddLowRankOfUnitary.lean#L18-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFixingKernelEqOneAddLowRankOfUnitary.lean#L18-L78

import Mathlib
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingKernelEqOneAddLowRankOfUnitary
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.QSA GlobalTheory.PlaneSU
open scoped TensorProduct Quaternion
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.PlaneSU
open Formalism.UG

theorem GlobalTheory.PlaneSU.eq_emb_of_fix {R : Type} [CommRing R] (c : R →+* R) (hc : ∀ x, c (c x) = x) (M : ℕ)
    (J : Matrix (Fin M) (Fin M) R) (hJ : IsUnit J.det) (A : Matrix (Fin M) (Fin 2) R)
    (B : Matrix (Fin 2) (Fin M) R) (H : Matrix (Fin 2) (Fin 2) R) (hBA : B * A = 1)
    (h1 : cT c A * J = H * B) (h2 : J * A = cT c B * H) (G : Matrix (Fin M) (Fin M) R)
    (hG : cT c G * J * G = J) (hN : G * (1 - A * B) = 1 - A * B) :
    G = emb A B (B * G * A) ∧ cT c (B * G * A) * H * (B * G * A) = H := by sorry
