-- Prove2me | Theorems.hex_f2.hex_52.Thm_HodgeComputer_Formal_CechDeRham_complex_doubleCech_swap_comm
-- name    : HodgeComputer.Formal.CechDeRham.complex_doubleCech_swap_comm
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T16:05:06.447258+00:00
-- url     : https://prove2.me/theorems/f252005f-16c3-586a-8905-66268887b125
-- title:
--   HodgeComputer lemma: complex doubleCech swap comm
-- statement:
--   Formal theorem `HodgeComputer.Formal.CechDeRham.complex_doubleCech_swap_comm` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Complex.lean

import Definitions.hex_0f.hex_57.Def_HodgeComputerFormal_CechDeRham_Complex2

open CategoryTheory AlgebraicGeometry

universe u

theorem HodgeComputer.Formal.CechDeRham.complex_doubleCech_swap_comm {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (U V : HodgeComputer.CechDeRham.FinAffineCover X) (m : ℕ) :
    ((HodgeComputer.CechDeRham.doubleCechBicomplex sX V U).totD m).comp
        (HodgeComputer.CechDeRham.doubleCechSwapLin sX U V m) =
      (HodgeComputer.CechDeRham.doubleCechSwapLin sX U V (m + 1)).comp
        ((HodgeComputer.CechDeRham.doubleCechBicomplex sX U V).totD m) := by
  sorry
