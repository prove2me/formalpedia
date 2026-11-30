-- Prove2me | Theorems.hex_fc.hex_1b.Thm_Erdos274_ExactEight_transitive_or_dvd
-- name    : Erdos274.ExactEight.transitive_or_dvd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:44.24588+00:00
-- url     : https://prove2.me/theorems/fc1b133e-4636-48bb-956a-a49a6203b422
-- title:
--   Exact Eight: transitive or dvd
-- statement:
--   **A `p`-group moving `p + 1` cosets.**
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExactEight.lean#L55-L150
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExactEight.lean#L55-L150

module
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock
public import Definitions.hex_9c.hex_28.Def_Erdos274_KnownCases_Solvable_ExactEight
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ExactEight
open MulAction QuotientShadow SevenJoin Chamber CyclotomicBlock
universe u v
variable {H : Type u} [Group H] [Finite H]

theorem Erdos274.ExactEight.transitive_or_dvd {p : ℕ} [hp : Fact p.Prime] {Y₀ Y P : Subgroup H}
    (hP : IsPGroup p P) (hPY : P ≤ Y) (hY₀ : Y₀.index = p + 1)
    (hnt : ∃ x ∈ P, ∃ b : H, b * x * b⁻¹ ∉ Y₀) :
    (∀ h : H, ∃ a ∈ Y₀, ∃ b ∈ Y, h = a * b) ∨ (p + 1) ∣ Y.index := by sorry
