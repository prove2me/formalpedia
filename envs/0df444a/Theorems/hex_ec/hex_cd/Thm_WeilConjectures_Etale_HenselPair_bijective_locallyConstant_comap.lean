-- Prove2me | Theorems.hex_ec.hex_cd.Thm_WeilConjectures_Etale_HenselPair_bijective_locallyConstant_comap
-- name    : WeilConjectures.Etale.HenselPair.bijective_locallyConstant_comap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:57:12.202297+00:00
-- url     : https://prove2.me/theorems/eccd5f01-1777-530b-a10e-0602503b6881
-- title:
--   Locally constant functions on $\operatorname{Spec}R$ and $\operatorname{Spec}R/J$ when idempotents lift
-- statement:
--   Let $R$ be a ring and $J$ an ideal contained in the Jacobson radical such that every idempotent of $R/J$ lifts to an idempotent of $R$. For every type $M$, restriction along $\operatorname{Spec}R/J\to\operatorname{Spec}R$ is a bijection between locally constant $M$-valued functions.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 11.6 (tag 09XI): characterizations of henselian pairs (lifting along étale maps, idempotents of finite and integral algebras, Gabber's criterion), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ca.hex_a3.Def_WeilConjectures_Etale_HenselianLocConst

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.HenselPair
open PrimeSpectrum
universe u v w
variable {R : Type u} [CommRing R] (J : Ideal R)

theorem WeilConjectures.Etale.HenselPair.bijective_locallyConstant_comap (hJ : J ≤ Ideal.jacobson ⊥)
    (hidem : ∀ ē : R ⧸ J, IsIdempotentElem ē → ∃ e : R, IsIdempotentElem e ∧
      Ideal.Quotient.mk J e = ē)
    (M : Type w) :
    Function.Bijective (fun f : LocallyConstant (PrimeSpectrum R) M ↦ f.comap (specQuotMap J)) := by sorry
