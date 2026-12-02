-- Prove2me | Theorems.hex_ec.hex_ff.Thm_HodgeComputer_Formal_CechDeRham_kunnethAlgebra_tensorFib_qi
-- name    : HodgeComputer.Formal.CechDeRham.kunnethAlgebra_tensorFib_qi
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T16:15:41.432152+00:00
-- url     : https://prove2.me/theorems/ecff2b4b-cab3-5eed-bb5b-21d234010bbf
-- title:
--   HodgeComputer lemma: kunnethAlgebra tensorFib qi
-- statement:
--   Formal theorem `HodgeComputer.Formal.CechDeRham.kunnethAlgebra_tensorFib_qi` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethAlgebra.lean

import Definitions.hex_b2.hex_7e.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebraFib

universe u v

theorem HodgeComputer.Formal.CechDeRham.kunnethAlgebra_tensorFib_qi {K : Type u} [CommRing K] {A B C : HodgeComputer.CechDeRham.KComplex.{u, v} K}
    (f : HodgeComputer.CechDeRham.KChainMap A B) (hB : B.IsNatSupported) :
    (HodgeComputer.CechDeRham.tensorFibMap (C := C) f hB).IsQuasiIso := by
  sorry
