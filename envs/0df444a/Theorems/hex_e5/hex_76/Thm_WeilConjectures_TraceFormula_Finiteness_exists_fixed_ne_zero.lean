-- Prove2me | Theorems.hex_e5.hex_76.Thm_WeilConjectures_TraceFormula_Finiteness_exists_fixed_ne_zero
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_fixed_ne_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:45:55.933178+00:00
-- url     : https://prove2.me/theorems/e576f1c3-90b8-5ebb-a67a-be34e8ba2f59
-- title:
--   A p-group acting on a nonzero ℓ-torsion module has a nonzero fixed vector
-- statement:
--   Let $M/E$ be finite Galois with $\mathrm{Gal}(M/E)$ an $\ell$-group, and $N$ a sheaf on $\operatorname{Spec}E$ whose sections over $\operatorname{Spec}M$ form a finite nonzero group killed by $\ell$. Then some nonzero section over $\operatorname{Spec}M$ is fixed by $\mathrm{Gal}(M/E)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_84.hex_2f.Def_WeilConjectures_Etale_GaloisNerve

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable (E M : Type) [Field E] [Field M] [Algebra E M] [FiniteDimensional E M] [IsGalois E M]

theorem WeilConjectures.TraceFormula.Finiteness.exists_fixed_ne_zero (ℓ : ℕ) [Fact ℓ.Prime] (hP : IsPGroup ℓ Gal(M/E))
    (N : SmallEtaleAbelianSheaf (SpecK E)) [Finite (ToType (N.obj.obj (op (etaleObj E M))))]
    (hS : Nontrivial (ToType (N.obj.obj (op (etaleObj E M)))))
    (hℓ : ∀ s : ToType (N.obj.obj (op (etaleObj E M))), ℓ • s = 0) :
    ∃ v : ToType (N.obj.obj (op (etaleObj E M))), v ≠ 0 ∧
      ∀ σ : Gal(M/E), N.obj.map (autHom E E M σ).op v = v := by sorry
