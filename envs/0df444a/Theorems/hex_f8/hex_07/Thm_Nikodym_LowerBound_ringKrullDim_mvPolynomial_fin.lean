-- Prove2me | Theorems.hex_f8.hex_07.Thm_Nikodym_LowerBound_ringKrullDim_mvPolynomial_fin
-- name    : Nikodym.LowerBound.ringKrullDim_mvPolynomial_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:58:42.490906+00:00
-- url     : https://prove2.me/theorems/f8075f6a-a025-415b-ad7f-5ff29449c130
-- title:
--   Lower Bound: ring Krull Dim mv Polynomial fin
-- statement:
--   Blueprint A01: `dim P_d = d`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L60-L64
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L60-L64

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.ringKrullDim_mvPolynomial_fin :
    ringKrullDim (MvPolynomial (Fin d) K) = (d : WithBot ℕ∞) := by sorry
