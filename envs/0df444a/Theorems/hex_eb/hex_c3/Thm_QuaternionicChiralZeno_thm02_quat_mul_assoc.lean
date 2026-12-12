-- Prove2me | Theorems.hex_eb.hex_c3.Thm_QuaternionicChiralZeno_thm02_quat_mul_assoc
-- name    : QuaternionicChiralZeno.thm02_quat_mul_assoc
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:48:35.515711+00:00
-- url     : https://prove2.me/theorems/ebc34197-7b78-50ca-a4ce-0bd0602d5fae
-- title:
--   Thm02 quat mul assoc: Theorem 2: Quaternion multiplication is associative
-- statement:
--   Theorem 2: Quaternion multiplication is associative.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuaternionicChiralZeno.thm02_quat_mul_assoc` from `lean/QuaternionicChiralZenoCurvature.lean` (`ARR-2026-6CP940BKE88ET8R2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quaternionic Reduction, Chiral Curvature Rectification, the Hormander Escape Trichotomy, and the Coherent Quantum Zeno Curvature Deficit for Driven Lindblad Sem", AIRR.SCIENCE record ARR-2026-6CP940BKE88ET8R2, https://airr.science/papers/ARR-2026-6CP940BKE88ET8R2/ — lean/QuaternionicChiralZenoCurvature.lean#L47-L52

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem QuaternionicChiralZeno.thm02_quat_mul_assoc (a b c : Quat) :
    (a.mul b).mul c = a.mul (b.mul c) := by sorry
