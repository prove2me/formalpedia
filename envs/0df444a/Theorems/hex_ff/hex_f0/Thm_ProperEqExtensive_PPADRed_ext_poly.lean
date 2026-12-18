-- Prove2me | Theorems.hex_ff.hex_f0.Thm_ProperEqExtensive_PPADRed_ext_poly
-- name    : ProperEqExtensive.PPADRed.ext_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:19:44.876594+00:00
-- url     : https://prove2.me/theorems/fff0cf15-2aec-5f78-819e-0d8b2672fe23
-- title:
--   Extraction LP: polynomial-time vertex and rounding
-- statement:
--   **Algorithmic part of the extraction step** of the PPAD membership proof for exact normal-form proper equilibria of polymatrix extensive-form games.
--
--   There is a polynomial-time map $P'$ with the following property. Let $\Gamma$ be an extensive-form game, let $z\in\mathbb Q^N$, and let $Q = Q_x(\hat\varepsilon)$ be the extraction polyhedron at $\hat\varepsilon = 2^{-(|\langle\Gamma\rangle|+10)^6}$, frozen at the pattern of the profile $x$ stored in $z$ (definition `ProperEqExtensive_PPADRed_Ext`). If $Q$ is nonempty and bounded, then on input $(\langle\Gamma\rangle, \langle z\rangle)$ the map $P'$ outputs the code of the profile obtained by rounding the coordinates of some vertex $v$ of $Q$ to continued-fraction convergents with denominator at most $2^{(|\langle\Gamma\rangle|+10)^3}$.
--
--   The algorithm proceeds in four steps:
--
--   1. Parse $\Gamma$ and $z$.
--   2. Compute the linearised utilities, the frozen best actions and the order of the frozen values exactly over $\mathbb Q$, and write down the polynomially many rows of $Q$. All numbers involved have polynomially many bits.
--   3. Call an exact polynomial-time LP vertex oracle.
--   4. Round each coordinate with the Euclidean continued-fraction algorithm and print the profile.
-- source:
--   arXiv:2602.10096v1, Theorem 5.7 (PPAD membership; extraction via LP (4), Lemma 5.4)

import Mathlib
import Definitions.hex_59.hex_3d.Def_ProperEqExtensive_PPADRed_Ext

namespace ProperEqExtensive.PPADRed

open ProperEqExtensive

theorem ext_poly : ∃ P' : List (Option (Bool ⊕ Bool)) → List Bool, CookPvsNP.PolyTimeComputable P' ∧ ∀ (Γ : EFG) (N : ℕ) (z : Fin N → ℚ), (Ext.extPoly Γ (Ext.zProf Γ z) (ppadEps Γ)).Nonempty → (∃ B : ℝ, ∀ x ∈ Ext.extPoly Γ (Ext.zProf Γ z) (ppadEps Γ), ∀ c, |x c| ≤ B) → ∃ l : List ℚ, (fun c : Fin Γ.dim => ((l.getD c 0 : ℚ) : ℝ)) ∈ Set.extremePoints ℝ (Ext.extPoly Γ (Ext.zProf Γ z) (ppadEps Γ)) ∧ P' (pairCode Γ.enc (encRatVec z)) = Γ.encProfile (Ext.extOut Γ l) := by sorry

end ProperEqExtensive.PPADRed
