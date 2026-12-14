-- Prove2me | Theorems.hex_f7.hex_db.Thm_GaussRepeaterNoGo_fock_weyl_operator_action
-- name    : GaussRepeaterNoGo.fock_weyl_operator_action
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:21:07.341546+00:00
-- url     : https://prove2.me/theorems/f7db89c6-2e02-5820-bc5d-4f6a8f222d7a
-- title:
--   Weyl displacement matrices act isometrically on the full Fock space
-- statement:
--   Let $I$ be a finite set of modes. The product displacement matrices on the number basis $\mathbb N^I$ act on the full Fock space $\ell^2(\mathbb N^I)$ by complex-linear isometries $W(a)$ indexed by $a\in\mathbb C^I$. The action on every vector is represented by convergent matrix-row sums. These operators obey
--   $$W(0)=1,\qquad W(a)W(b)=\exp\!\left(\frac12\sum_{j\in I}(a_j\overline{b_j}-\overline{a_j}b_j)\right)W(a+b).$$
--   The operator formulation permits comparison of vacuum orbits when constructing symplectic changes of Gaussian coordinates.
-- source:
--   https://arxiv.org/html/2606.05097v2, Preliminaries on bosonic systems and Gaussian unitaries

import Mathlib
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14

open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace GaussRepeaterNoGo

theorem fock_weyl_operator_action {I : Type} [Fintype I] [DecidableEq I] :
    ∃ W : (I → ℂ) → Hilbert (Occupation I) →ₗᵢ[ℂ] Hilbert (Occupation I),
      (∀ (a : I → ℂ) (x : Hilbert (Occupation I)) (u : Occupation I),
        HasSum (fun v : Occupation I => (∏ i, displacementMatrix (a i) (u i) (v i)) * x v) (W a x u)) ∧
      W 0 = LinearIsometry.id ∧
      ∀ (a b : I → ℂ) (x : Hilbert (Occupation I)),
        W a (W b x) = (∏ i, Complex.exp ((a i * star (b i) - star (a i) * b i) / 2)) • W (a+b) x := by sorry

end GaussRepeaterNoGo
