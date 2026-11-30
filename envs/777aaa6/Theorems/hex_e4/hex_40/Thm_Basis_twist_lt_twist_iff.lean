-- Prove2me | Theorems.hex_e4.hex_40.Thm_Basis_twist_lt_twist_iff
-- name    : Basis.twist_lt_twist_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T10:14:48.417937+00:00
-- url     : https://prove2.me/theorems/e440552a-3fcb-48ab-ada9-1599c52131aa
-- title:
--   Basis: twist lt twist iff
-- statement:
--   The Basis construction uses the twist lt twist iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/chrisflav/bruhat-tits/blob/1d61dd553feb2d1ed35c249298304b818765779c/BruhatTits/Lattice/Construction.lean#L239-L259
-- source:
--   https://github.com/chrisflav/bruhat-tits/blob/1d61dd553feb2d1ed35c249298304b818765779c/BruhatTits/Lattice/Construction.lean#L239-L259

import Definitions.hex_07.hex_e4.Def_BruhatTits_Lattice_Basic
import Definitions.hex_b3.hex_f7.Def_BruhatTits_Utils_ValuationRings
import Definitions.hex_7f.hex_55.Def_BruhatTits_Lattice_Construction
set_option autoImplicit false
suppress_compilation
variable {K : Type*} [Field K]
variable {R : Subring K}
open BruhatTits
open Basis
variable {ι : Type*}
open BigOperators

theorem Basis.twist_lt_twist_iff [Fintype ι] (b : Basis ι K (ι → K)) {ϖ : R} (hϖ : Irreducible ϖ) (f g : ι → ℤ) :
    (b.twist hϖ f).toSubmodule (R := R) < (b.twist hϖ g).toSubmodule (R := R) ↔
      g ≤ f ∧ ∃ i, g i < f i := by sorry
