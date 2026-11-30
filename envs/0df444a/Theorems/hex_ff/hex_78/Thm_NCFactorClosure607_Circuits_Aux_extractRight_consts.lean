-- Prove2me | Theorems.hex_ff.hex_78.Thm_NCFactorClosure607_Circuits_Aux_extractRight_consts
-- name    : NCFactorClosure607.Circuits.Aux.extractRight_consts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:57:11.000778+00:00
-- url     : https://prove2.me/theorems/ff78c4ea-9b1b-4afd-9622-3d0dbeb0ed06
-- title:
--   Constants of the extraction circuit
-- statement:
--   Let $C$ be a noncommutative circuit over a field $F$ and let $(v, c, (d_1,\dots,d_b))$ be cofactor data (a word $v$ of length $b$, a scalar $c$, and a list of scalars). The extraction circuit $\mathrm{extractRight}(C,\text{data})$ of Lemma 4.1 (matrix substitution followed by multiplication with $c^{-1}$; for $b=0$ just multiplication of the output by $c^{-1}$) uses only constants of $C$ together with the constants
--   $$0,\quad 1,\quad c^{-1},\quad -d_\ell\,c^{-1}\ (1\le \ell\le b).$$
--
--   This is the constant clause of Theorem 1.1: the factor circuits are built from the input circuit and the supplied cofactor data only (§2.1, p.6 lists exactly these additional constants).
--
--   **Formalization Note** No validity or well-formedness hypothesis is needed: the construction only ever writes the constants listed above.
-- source:
--   V. Arvind, P. S. Joglekar, Factor Closure in Noncommutative Algebraic Complexity, STOC 2027 submission #607, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/607.pdf, §2.1 p.6 and Theorem 1.1 p.2-3

import Mathlib
import Definitions.hex_77.hex_b2.Def_NCFactorClosure607_Circuits_Extraction

namespace NCFactorClosure607.Circuits.Aux

theorem extractRight_consts {F : Type*} [Field F] {X : Type*} (C : Circuit F X)
    (data : CofactorData F X) :
    (extractRight C data).consts ⊆ C.consts ∪ data.constSet := by sorry

end NCFactorClosure607.Circuits.Aux
