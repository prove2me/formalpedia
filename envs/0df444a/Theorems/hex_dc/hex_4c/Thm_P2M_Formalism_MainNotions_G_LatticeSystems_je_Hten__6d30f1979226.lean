-- Prove2me | Theorems.hex_dc.hex_4c.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_je_Hten__6d30f1979226
-- name    : P2M_Formalism_MainNotions_G_LatticeSystems_je_Hten__6d30f1979226
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:03:07.095208+00:00
-- url     : https://prove2.me/theorems/dc4c750b-c0ab-5cf5-a13f-0bf4d1a252bd
-- title:
--   P2 M Formalism Main Notions G Lattice Systems je Hten  6d30f1979226: P2 M Formalism Main Notions G Lattice Systems je Hten  6d30f1979226
-- statement:
--   The P2 M Formalism Main Notions G Lattice Systems je Hten  6d30f1979226 construction uses the P2 M Formalism Main Notions G Lattice Systems je Hten  6d30f1979226 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2960-L2974
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2960-L2974

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0

theorem P2M_Formalism_MainNotions_G_LatticeSystems_je_Hten__6d30f1979226 {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] (hI : H0IndepOfBasis O Kf) {n' m : ℕ}
    (lam0 : Fin n' → Fin (m + 1) → ℤ) (hdom : ∀ s, Antitone (lamAt lam0 s))
    (g : Fin n' → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hg : ∀ s, IsUnit (g s).det)
    (Λ Λ' : Fin n' → Submodule O (Fin (m + 1) → Kf)) (hΛ : ∀ s, IsLattice O (Λ s))
    (hΛ' : ∀ s, Λ' s = (Λ s).map ((Matrix.mulVecLin (g s)).restrictScalars O))
    (z : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) (hz : z ∈ Hten O lam0 Λ) :
    je_rho Kf lam0 g z ∈ Hten O lam0 Λ' := by sorry

alias «Formalism».«MainNotions».«G».«LatticeSystems».«je_Hten'» := P2M_Formalism_MainNotions_G_LatticeSystems_je_Hten__6d30f1979226
