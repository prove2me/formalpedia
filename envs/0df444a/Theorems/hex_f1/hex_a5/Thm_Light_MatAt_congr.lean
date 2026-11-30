-- Prove2me | Theorems.hex_f1.hex_a5.Thm_Light_MatAt_congr
-- name    : Light.MatAt.congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T07:34:50.631471+00:00
-- url     : https://prove2.me/theorems/f1a58dc6-962f-4c5d-9915-c2b3a0794c0b
-- title:
--   Mat At: congr
-- statement:
--   A matrix stays where it is if its cells do not change.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Lib/Seg.lean#L204-L208
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Lib/Seg.lean#L204-L208

module
public import Definitions.hex_d2.hex_9b.Def_Submission_ThreeSumApsp_Lang_Logic
public import Definitions.hex_62.hex_2a.Def_Submission_ThreeSumApsp_Lang_Regions
public import Definitions.hex_e0.hex_26.Def_Submission_ThreeSumApsp_Util_Index
public import Definitions.hex_a0.hex_04.Def_Submission_ThreeSumApsp_Util_List
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.SuccPred
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Tactic.Positivity
public import Definitions.hex_6c.hex_66.Def_Submission_ThreeSumApsp_Lang_Lib_Seg
set_option autoImplicit false
public section
open Light
open ThreeSumApsp
variable {μ μ' μ'' : ℕ → ℤ} {a b n : ℕ} {l l₁ l₂ : List ℤ} {x : ℤ}

theorem Light.MatAt.congr {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℤ} (h : MatAt μ a A)
    (he : ∀ b, a ≤ b → b < a + n * k → μ' b = μ b) : MatAt μ' a A := by sorry
