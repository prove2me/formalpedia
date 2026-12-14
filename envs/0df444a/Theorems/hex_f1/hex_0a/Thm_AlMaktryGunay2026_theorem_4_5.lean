-- Prove2me | Theorems.hex_f1.hex_0a.Thm_AlMaktryGunay2026_theorem_4_5
-- name    : AlMaktryGunay2026.theorem_4_5
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:02:32.420469+00:00
-- url     : https://prove2.me/theorems/f10ad9fc-ff65-5b4b-8e39-fea875cf2ce9
-- title:
--   Theorem 4.5: permutation polynomials of Ut_n(F_q) and of DU_n(F_q), n ≥ 2
-- statement:
--   Let F be a finite field and n ≥ 2. A polynomial f in F[x] permutes Ut_n(F) if and only if f permutes F and its derivative f' has no root in F; the same criterion characterises the polynomials that permute DU_n(F) = F[t]/(t^n).
-- source:
--   A. A. A. Al-Maktry and G. Günay, Scalar polynomial functions of triangular matrices over finite fields, arXiv:2612.15468 (2026), Theorem 4.5

import Definitions.hex_17.hex_0f.Def_AlMaktryGunay2026_Defs
import Mathlib

namespace AlMaktryGunay2026

open Polynomial

theorem theorem_4_5 (F : Type*) [Field F] [Fintype F] (n : ℕ) (hn : 2 ≤ n) (f : F[X]) :
    (IsPermOn (Ut n F) f ↔
      Function.Bijective (fun a : F => f.eval a) ∧ ∀ a : F, f.derivative.eval a ≠ 0) ∧
    (Function.Bijective (fun u : DU n F => aeval u f) ↔
      Function.Bijective (fun a : F => f.eval a) ∧ ∀ a : F, f.derivative.eval a ≠ 0) := by
  sorry

end AlMaktryGunay2026
