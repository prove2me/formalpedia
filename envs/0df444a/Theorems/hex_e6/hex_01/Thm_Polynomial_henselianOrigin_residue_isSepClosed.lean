-- Prove2me | Theorems.hex_e6.hex_01.Thm_Polynomial_henselianOrigin_residue_isSepClosed
-- name    : Polynomial.henselianOrigin_residue_isSepClosed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:23.333916+00:00
-- url     : https://prove2.me/theorems/e6010e0e-58cc-545d-94e5-3e492f660d9b
-- title:
--   The residue field of $R\langle t\rangle$ is separably closed
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. If $R$ is local with separably closed residue field, so is $R\langle t\rangle$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 155.1 (tag 04GN), p. 420. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_67.hex_11.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy2
import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation

open WeilConjectures WeilConjectures.Etale
open Polynomial
set_option autoImplicit false
universe u
open IsLocalRing
open WeilConjectures.Etale.Henselization

theorem Polynomial.henselianOrigin_residue_isSepClosed
    (R : Type u) [CommRing R] [IsLocalRing R] [IsSepClosed (ResidueField R)] :
    IsSepClosed (ResidueField (henselianOrigin R)) := by sorry
