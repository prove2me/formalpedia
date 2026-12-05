-- Prove2me | Definitions.hex_28.hex_b5.Def_CapacityGap_QualitativeParameters
-- name    : CapacityGap_QualitativeParameters
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:54:42.969083+00:00
-- url     : https://prove2.me/theorems/28b58ef5-4f5d-585a-9a51-e91568df4df3
-- title:
--   Contact parameters for the qualitative separation
-- statement:
--   Contact parameters for the qualitative separation. A single finite
--   prime is chosen before taking the cofinal sequence of channel dimensions.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/QualitativeParameters.lean

import Definitions.hex_4d.hex_12.Def_CapacityGap_Contact
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! Contact parameters for the qualitative separation. A single finite
prime is chosen before taking the cofinal sequence of channel dimensions. -/
noncomputable section
namespace Nonadditivity.QualitativeParameters
open Contact

structure Bounds (p : ℕ) where
  root : ℝ
  k : ℝ
  u : ℝ
  l : ℝ
  theta : ℝ
  L : ℝ
  root_eq : root=Nat.sqrt p
  k_eq : k=(p:ℝ)-1
  u_eq : u=((p:ℝ)-root)/(root*((p:ℝ)-1))
  l_eq : l=((p:ℝ)-root)/((p:ℝ)+root^2-2*root)
  theta_eq : theta=Real.log ((p:ℝ)/root)
  L_eq : L=Real.log (p:ℝ)
  kpos : 0<k
  root_pos : 0<root
  u_pos : 0<u
  u_lt_one : u<1
  contact : l=u*(1+k*u)/(1+k*u^2)
  ratio : 1+k*u=(p:ℝ)/root
  retention_lo : 0.49≤l
  retention_hi : l≤0.51
  rate : L/2≤theta
  log_root : Real.log root ≤ L/2
  moment_weight : k*u^2 ≤ 1.02



end Nonadditivity.QualitativeParameters


