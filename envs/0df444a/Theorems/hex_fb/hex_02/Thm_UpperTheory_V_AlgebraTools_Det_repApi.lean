-- Prove2me | Theorems.hex_fb.hex_02.Thm_UpperTheory_V_AlgebraTools_Det_repApi
-- name    : UpperTheory.V.AlgebraTools.Det.repApi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:57:47.160955+00:00
-- url     : https://prove2.me/theorems/fb0294f3-3771-440d-8d51-d3d98036c89e
-- title:
--   Det: rep Api
-- statement:
--   The Det construction uses the rep Api property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/DeterminantRepresentations/RepApi.lean#L59-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/DeterminantRepresentations/RepApi.lean#L59-L130

import Definitions.hex_76.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_RepAlg
import Definitions.hex_a4.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_RepApi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial UpperTheory.V.W

theorem UpperTheory.V.AlgebraTools.Det.repApi :
    ∀ {n : ℕ} {A G : Type} [CommRing A] [Group G] (ρ : G →* Matrix (Fin n) (Fin n) A),
    (∀ y, (GDet.ofRep ρ).chi y = (GDet.repAlg ρ A y).charpoly) ∧
    (∀ g, (GDet.ofRep ρ).chi (MonoidAlgebra.single g 1) = (ρ g).charpoly) ∧
    (0 < n → ∀ y, (GDet.ofRep ρ).tr y = (GDet.repAlg ρ A y).trace) ∧
    (∀ g, (GDet.ofRep ρ).lam n (MonoidAlgebra.single g 1) = (ρ g).det) ∧
    (∀ y, GDet.repAlg ρ A y = 0 → (GDet.ofRep ρ).Kills y) ∧
    (∀ {A' : Type} [CommRing A'] (f : A →+* A'), (GDet.ofRep ρ).map f = GDet.ofRep ((RingHom.mapMatrix f).toMonoidHom.comp ρ)) ∧
    (∀ {H : Type} [Group H] (φ : H →* G), (GDet.ofRep ρ).comap φ = GDet.ofRep (ρ.comp φ)) ∧
    (∀ (ρ' : G →* Matrix (Fin n) (Fin n) A) (P : GL (Fin n) A), (∀ g, (P : Matrix (Fin n) (Fin n) A) * ρ' g = ρ g * P) → GDet.ofRep ρ' = GDet.ofRep ρ) := by sorry
