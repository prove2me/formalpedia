-- Prove2me | Theorems.hex_e5.hex_28.Thm_GlobalTheory_T_exists_coeff_pullback_baseChangeStableSectionBasis
-- name    : GlobalTheory.T.exists_coeff_pullback_baseChangeStableSectionBasis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:19:53.464875+00:00
-- url     : https://prove2.me/theorems/e5280668-9193-5d75-b71e-375832ececf5
-- title:
--   T: exists coeff pullback base Change Stable Section Basis
-- statement:
--   The T construction uses the exists coeff pullback base Change Stable Section Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoeffPullbackBaseChangeStableSectionBasisStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoeffPullbackBaseChangeStableSectionBasisStatement.lean#L11-L12

import Mathlib
import Definitions.hex_31.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffPullbackBaseChangeStableSectionBasis
import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_7f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffPullbackBaseChangeStableSectionBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_coeff_pullback_baseChangeStableSectionBasis : ∀ (Rg : Type) [CommRing Rg] (A : Over (Sp Rg)) [GrpObj A] (L : LB A.left) (k : ℕ) (mA : ℕ) (bA : Fin mA → LB.Sec (LPow A L (k : ℤ) (topS Rg))), IsBCBasis A L k bA → ∀ (R : Type) [CommRing R] (t : Sp R ⟶ Sp Rg) (A' : Over (Sp R)) (φA' : A'.left ⟶ A.left), IsPullback φA' A'.hom A.hom t → ∀ (ψA : A'.left ⟶ (topS Rg ⊗ A).left), ψA ≫ (snd (topS Rg) A).left = φA' → ∀ s : LB.Sec (powPull L (ψA ≫ (snd (topS Rg) A).left) (k : ℤ)), ∃ c : Fin mA → Γ(Sp R, ⊤), ∀ q : Fin 1 → L.ι, s.f q = ∑ i, (A'.hom.appLE ⊤ (LB.wchart L (fun _ : Fin 1 => ψA ≫ (snd (topS Rg) A).left) q) (fun _ _ => trivial)).hom (c i) * (ψA.appLE (LB.wchart L (fun _ : Fin 1 => (snd (topS Rg) A).left) q) (LB.wchart L (fun _ : Fin 1 => ψA ≫ (snd (topS Rg) A).left) q) (GlobalTheory.HomFixMat.wchart_comp_le L ψA (snd (topS Rg) A).left q)).hom ((bA i).f q) := by sorry
