-- Prove2me | Theorems.hex_dd.hex_7d.Thm_GlobalTheory_AV_AbVar_exists_nsmul_eq_of_tmap_eq_smul
-- name    : GlobalTheory.AV.AbVar.exists_nsmul_eq_of_tmap_eq_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:00:46.61499+00:00
-- url     : https://prove2.me/theorems/dd7d3fad-c67d-56ea-9f06-176c29ad3bc1
-- title:
--   Ab Var: exists nsmul eq of tmap eq smul
-- statement:
--   The Ab Var construction uses the exists nsmul eq of tmap eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNsmulEqOfTateModuleMapEqSmul.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNsmulEqOfTateModuleMapEqSmul.lean#L13-L21

import Mathlib
import Definitions.hex_d6.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulEqOfKillsTorsion
import Definitions.hex_d5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TlLevSurjKer
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_2d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulEqOfTateModuleMapEqSmul
import Theorems.hex_62.hex_17.Thm_GlobalTheory_ZM_OpenFamily_Covered_tmap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar

theorem GlobalTheory.AV.AbVar.exists_nsmul_eq_of_tmap_eq_smul : ∀ (K : Type) [Field K] (l : ℕ) [Fact l.Prime], (l : K) ≠ 0 →
    ∀ (A B : AbVar K) (f : A ⟶ B) (φ : Tl l A →ₗ[ℤ_[l]] Tl l B),
      tmap l A B f = (l : ℤ_[l]) • φ → ∃ g : A ⟶ B, f = l • g := by sorry
