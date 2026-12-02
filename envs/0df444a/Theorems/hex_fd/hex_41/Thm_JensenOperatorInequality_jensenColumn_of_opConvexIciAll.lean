-- Prove2me | Theorems.hex_fd.hex_41.Thm_JensenOperatorInequality_jensenColumn_of_opConvexIciAll
-- name    : JensenOperatorInequality.jensenColumn_of_opConvexIciAll
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:52:55.951478+00:00
-- url     : https://prove2.me/theorems/fd41120e-7cb9-56cc-b8ed-89ded9dc6cb9
-- title:
--   Jensen Operator Inequality: jensen Column of op Convex Ici All
-- statement:
--   Localized version of Theorem 2.5.2, `(i) ⇒ (v)`, on the nonnegative half-line.
--
--   For a continuous, uniformly operator-convex function on `[0, ∞)` with `f(0) ≤ 0`,
--   this is the binary contractive-column Jensen inequality.
--
--   Source: Fumio Hiai, "Matrix Analysis: Matrix Monotone Functions, Matrix Means, and
--   Majorization", Interdisciplinary Information Sciences 16 (2010), 139–248, Theorem 2.5.2.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/JensenOperatorInequality.lean#L120-L152
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/JensenOperatorInequality.lean#L120-L152

import Definitions.hex_5c.hex_43.Def_Quantum_TraceInequality_JensenOperatorInequalityIImpIV
import Definitions.hex_96.hex_17.Def_Quantum_TraceInequality_JensenOperatorInequality
set_option autoImplicit true
set_option linter.style.longLine false
open JensenOperatorInequality
universe u
open LownerHeinzTheorem
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
attribute [local instance] JensenOperatorInequality._p2m_local_instance_731ddc9252_32
attribute [local instance] JensenOperatorInequality._p2m_local_instance_731ddc9252_33
attribute [local instance] JensenOperatorInequality._p2m_local_instance_731ddc9252_34
attribute [local instance] JensenOperatorInequality._p2m_local_instance_731ddc9252_37

theorem JensenOperatorInequality.jensenColumn_of_opConvexIciAll {f : ℝ → ℝ}
    (hf : OperatorConvexIciAllContNonposAtZero.{u} f) :
    JensenContractiveColumnCondition (ℋ := ℋ) f := by sorry
