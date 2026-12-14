-- Prove2me | Theorems.hex_e3.hex_06.Thm_GaussRepeaterNoGo_symplectic_weyl_isometric_realization
-- name    : GaussRepeaterNoGo.symplectic_weyl_isometric_realization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:35:36.174286+00:00
-- url     : https://prove2.me/theorems/e306e22a-a896-5251-ba8b-ff52e7f3ba33
-- title:
--   Isometric Fock realization of real symplectic transformations on Weyl operators
-- statement:
--   Fix a finite number of modes $n$. Use grouped quadrature coordinates $t=(q,p)\in\mathbb R^{2n}$ and displacement amplitudes $a(t)=(-p+iq)/\sqrt2$. The Fock displacement matrices act by linear isometries $W(a)$ with convergent matrix-row sums on every Fock vector. Every real matrix $T$ with $T^\top\Omega T=\Omega$, for the canonical symplectic form $\Omega$, admits a linear isometry $U$ on the same Fock space satisfying
--   $$U W(a(t))=W(a(Tt))U\quad\text{for all }t.$$
--   The intertwining law realizes the symplectic correction on the Weyl characteristic functions used in the Gaussian repeater proof.
-- source:
--   https://arxiv.org/html/2606.05097v2, Preliminaries on Gaussian unitaries and proof of Theorem 1, symplectic corrections

import Mathlib
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace GaussRepeaterNoGo

theorem symplectic_weyl_isometric_realization (n : ℕ) :
    ∃ W : (Fin n → ℂ) → Hilbert (Occupation (Fin n)) →ₗᵢ[ℂ] Hilbert (Occupation (Fin n)),
      (∀ (a : Fin n → ℂ) (x : Hilbert (Occupation (Fin n))) (u : Occupation (Fin n)),
        HasSum (fun v : Occupation (Fin n) => (∏ i, displacementMatrix (a i) (u i) (v i)) * x v) (W a x u)) ∧
      ∀ (T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
        let Ω := Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0
        T.transpose * Ω * T = Ω →
        ∃ U : Hilbert (Occupation (Fin n)) →ₗᵢ[ℂ] Hilbert (Occupation (Fin n)),
          ∀ (t : Fin n ⊕ Fin n → ℝ) x,
            let a (s : Fin n ⊕ Fin n → ℝ) (i : Fin n) : ℂ :=
              (-(s (Sum.inr i) : ℂ) + Complex.I * (s (Sum.inl i) : ℂ)) / (Real.sqrt 2 : ℂ)
            U (W (a t) x) = W (a (T *ᵥ t)) (U x) := by sorry

end GaussRepeaterNoGo
