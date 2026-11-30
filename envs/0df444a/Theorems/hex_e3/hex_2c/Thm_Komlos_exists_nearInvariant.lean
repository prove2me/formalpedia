-- Prove2me | Theorems.hex_e3.hex_2c.Thm_Komlos_exists_nearInvariant
-- name    : Komlos.exists_nearInvariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:34:21.798171+00:00
-- url     : https://prove2.me/theorems/e32c18a2-9bf0-54f5-9fd9-81248bf5c3e3
-- title:
--   Komlos: exists near Invariant
-- statement:
--   Lemma 1.5: a probability distribution in `[-6, 6] ^ d` with mean zero and shift distance
--   at most `1 / 3` for every grid vector of Euclidean norm at most `1`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/NearInvariant.lean#L63-L84
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/NearInvariant.lean#L63-L84

module
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport
public import Definitions.hex_3c.hex_27.Def_Komlos_NearInvariant
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp

theorem Komlos.exists_nearInvariant {d N : ℕ} (hN : 0 < N) :
    ∃ P : (Fin d → ℝ) →₀ ℝ, IsDist P ∧ mean P = 0 ∧ (∀ x ∈ P.support, ‖x‖ ≤ 6) ∧
      ∀ g : Fin d → ℤ, (∑ k, ((g k : ℝ) / N) ^ 2) ≤ 1 →
        shiftDist P (gridEmb d N g) ≤ 3⁻¹ := by sorry
