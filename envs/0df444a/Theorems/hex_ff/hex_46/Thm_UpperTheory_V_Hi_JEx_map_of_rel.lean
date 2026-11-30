-- Prove2me | Theorems.hex_ff.hex_46.Thm_UpperTheory_V_Hi_JEx_map_of_rel
-- name    : UpperTheory.V.Hi.JEx.map_of_rel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:23.885707+00:00
-- url     : https://prove2.me/theorems/ff4660de-a027-51e5-a4c8-cfa6efbe74b3
-- title:
--   JEx: map of rel
-- statement:
--   The JEx construction uses the map of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/HeckePolynomialTorsion/MapOfRel.lean#L5-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/HeckePolynomialTorsion/MapOfRel.lean#L5-L37

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_2a.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckePolynomialTorsion_MapOfRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W

theorem UpperTheory.V.Hi.JEx.map_of_rel {l : ℕ} [Fact l.Prime] {F : GFrame l} {O : Type} [CommRing O] [IsLocalRing O]
    [Algebra ℤ_[l] O] {n : ℕ} {r : Resid F O n} (B : UniversalOrdinaryDeterminantRing r) (Λ : LamObj r) {T : Type} [CommRing T] [Algebra O T]
    [IsCO O T] (φ : Λ.Λ →ₐ[O] T) (D : GDet n T F.G₀) (ψ : ∀ v, Fin n → F.Gv v →* Tˣ) (hc : D.IsCont (maximalIdeal T))
    (hred : D.map (res O T : T →+* ResidueField O) = r.Dbar)
    (hpsi : ∀ v i, r.IsPsi v i (ψ v i) ∧ pushCh (φ : Λ.Λ →+* T) (Λ.κ v i) = (ψ v i).comp (F.Iv v).subtype)
    (hrel : (∀ i g, D.lam i (F.star O T n (MonoidAlgebra.single g 1)) = D.lam i (MonoidAlgebra.single g 1)) ∧
      (∀ v (g : Fin n → F.Gv v) (h : F.G₀), D.tr (MonoidAlgebra.single h 1 * F.oEl v (ψ v) g) = 0) ∧
      ∀ u, ∀ g ∈ r.Ip u, ∀ h : F.G₀, D.tr (MonoidAlgebra.single h 1 * (MonoidAlgebra.single g 1 - 1)) = 0) :
    ∃ f : B.B →ₐ[O] T, B.u.D.map f.toRingHom = D ∧ (∀ v i, pushCh f.toRingHom (B.u.ψ v i) = ψ v i) ∧
      ∀ b, f (Λ.toPair B.u b) = φ b := by sorry
