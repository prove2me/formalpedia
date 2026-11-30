-- Prove2me | Theorems.hex_93.hex_b1.Thm_Basis_smul_toSubmodule
-- name    : Basis.smul_toSubmodule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T10:18:51.63244+00:00
-- url     : https://prove2.me/theorems/93b111e0-92ca-41b8-979c-4e0c8de36437
-- title:
--   Basis: smul to Submodule
-- statement:
--   The Basis construction uses the smul to Submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/chrisflav/bruhat-tits/blob/1d61dd553feb2d1ed35c249298304b818765779c/BruhatTits/Lattice/Construction.lean#L477-L489
-- source:
--   https://github.com/chrisflav/bruhat-tits/blob/1d61dd553feb2d1ed35c249298304b818765779c/BruhatTits/Lattice/Construction.lean#L477-L489

import Definitions.hex_07.hex_e4.Def_BruhatTits_Lattice_Basic
import Definitions.hex_b3.hex_f7.Def_BruhatTits_Utils_ValuationRings
import Definitions.hex_7f.hex_55.Def_BruhatTits_Lattice_Construction
import Theorems.hex_f8.hex_57.Thm_Matrix_GeneralLinearGroup_smul_toSubmodule

set_option autoImplicit false
suppress_compilation
variable {K : Type*} [Field K]
variable {R : Subring K}
open BruhatTits
open Basis
variable {ι : Type*}
variable [Fintype ι]
open Pointwise

theorem Basis.smul_toSubmodule (a : Kˣ) (b : Basis ι K (ι → K)) :
    a • b.toSubmodule (R := R) = (a • b).toSubmodule := by sorry
