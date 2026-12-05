-- Prove2me | Theorems.hex_f4.hex_af.Thm_WeilConjectures_PoincareDuality_AcycLocal_tHens_baseChange
-- name    : WeilConjectures.PoincareDuality.AcycLocal.tHens_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:39.553686+00:00
-- url     : https://prove2.me/theorems/f4af0f80-c290-5339-a7b5-b335b6d3f0bf
-- title:
--   Henselization along (I, X) commutes with finite base change
-- statement:
--   For a finite $A$-algebra $A'$, the henselization of $A'[X]$ along $(IA',X)$ is the base change of `THens A I` to $A'$.
-- source:
--   SGA 4, tome 3 (re-edition), Exposé XV (M. Artin), Notation 2.3 and Corollaire 2.4, p. 127 (PDF p. 134): A{t}, the henselization of A[t] at (rad A, t), and A'{t} ≅ A' ⊗_A A{t} for A' finite over A. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open WeilConjectures.Etale.Henselization WeilConjectures.Etale
variable (A : Type) [CommRing A] (I : Ideal A)

theorem WeilConjectures.PoincareDuality.AcycLocal.tHens_baseChange (A' : Type) [CommRing A'] [Algebra A A'] [Module.Finite A A'] :
    letI := (tBase A I).toAlgebra
    Nonempty (THens A I ⊗[A] A' ≃+* THens A' (I.map (algebraMap A A'))) := by sorry
