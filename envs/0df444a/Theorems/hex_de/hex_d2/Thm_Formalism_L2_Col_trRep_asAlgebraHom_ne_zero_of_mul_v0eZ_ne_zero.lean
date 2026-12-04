-- Prove2me | Theorems.hex_de.hex_d2.Thm_Formalism_L2_Col_trRep_asAlgebraHom_ne_zero_of_mul_v0eZ_ne_zero
-- name    : Formalism.L2.Col.trRep_asAlgebraHom_ne_zero_of_mul_v0eZ_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:51:55.026192+00:00
-- url     : https://prove2.me/theorems/ded27c32-d1da-5378-b2e1-38b4a9d3bb18
-- title:
--   Col: tr Rep as Algebra Hom ne zero of mul v0e Z ne zero
-- statement:
--   The Col construction uses the tr Rep as Algebra Hom ne zero of mul v0e Z ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L42-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L42-L109

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG) {A : Type} [Group A] [Fintype A]
  (ι : A →* GLG X.E n SG) (hι : ∀ a w, (Λ w).NormBy (ι a w))
  {M : Type} [Group M] [Fintype M] (j : M →* A) (ε : M →* X.Kˣ)

theorem Formalism.L2.Col.trRep_asAlgebraHom_ne_zero_of_mul_v0eZ_ne_zero (hj : Function.Injective j)
    (hscal : ∀ (ζ : M) (φ : (formGSD C Λ).EqFun), trRep C Λ ι hι (j ζ) φ = ((ε ζ : X.Kˣ) : X.K) • φ)
    (d : DecoSet X.E n ST SG) (v : C.V) (hv0 : v ≠ 0)
    (hfix : ∀ (γ : UF X.E n) (h : ↥Λ.grp), (γ, h.1) • d = d → ((Λ.chr h : X.Kˣ) : X.K) • C.rho γ v = v)
    (hfree : ∀ (γ : UF X.E n) (h : ↥Λ.grp) (t : A), (γ, h.1 * ι t) • d = d → ∃ ζ, j ζ = t)
    (a : MonoidAlgebra X.K A) (ha : a * v0eZ j ε ≠ 0) : (trRep C Λ ι hι).asAlgebraHom a ≠ 0 := by sorry
