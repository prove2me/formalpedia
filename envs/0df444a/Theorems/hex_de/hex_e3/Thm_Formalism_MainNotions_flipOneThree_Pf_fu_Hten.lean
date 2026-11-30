-- Prove2me | Theorems.hex_de.hex_e3.Thm_Formalism_MainNotions_flipOneThree_Pf_fu_Hten
-- name    : Formalism.MainNotions.flipOneThree.Pf.fu_Hten
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:59:59.008001+00:00
-- url     : https://prove2.me/theorems/dee31a6c-d3f0-5b3c-bc65-00082e5df848
-- title:
--   Pf: fu Hten
-- statement:
--   The Pf construction uses the fu Hten property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsTransportGL.lean#L151-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsTransportGL.lean#L151-L183

import Definitions.hex_26.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeIndep
import Definitions.hex_dc.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.fu_Hten {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] {n' m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)
    (hDom : IsDominant lam0) (γ : Fin n' → GL (Fin (m + 1)) Kf) (Λ Λ' : Fin n' → Submodule O (Fin (m + 1) → Kf))
    (hΛ : ∀ s, Λ' s = (Λ s).map (nt_phi O (γ s))) (P : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) :
    P ∈ Hten O lam0 Λ ↔ fuTT lam0 γ P ∈ Hten O lam0 Λ' := by sorry
