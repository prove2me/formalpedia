-- Prove2me | Theorems.hex_ee.hex_be.Thm_P2M_GlobalTheory_HomFixUniv_MapIff_gs_eval_Hom_be58d006b22f
-- name    : P2M_GlobalTheory_HomFixUniv_MapIff_gs_eval_Hom_be58d006b22f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:11:25.510281+00:00
-- url     : https://prove2.me/theorems/eebe3686-72d5-5dd6-b535-786b7cb34647
-- title:
--   P2 M Global Theory Hom Fix Univ Map Iff gs eval Hom be58d006b22f: P2 M Global Theory Hom Fix Univ Map Iff gs eval Hom be58d006b22f
-- statement:
--   The P2 M Global Theory Hom Fix Univ Map Iff gs eval Hom be58d006b22f construction uses the P2 M Global Theory Hom Fix Univ Map Iff gs eval Hom be58d006b22f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingFormsIffProportionalPullbacks.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingFormsIffProportionalPullbacks.lean#L35-L42

import Mathlib
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Definitions.hex_79.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingFormsIffProportionalPullbacks
import Theorems.hex_ac.hex_d7.Thm_GlobalTheory_HomFixMat_IsPullD_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.HomFixUniv GlobalTheory.HomFixUniv.MapIff
variable {X Z : Scheme.{0}}

theorem P2M_GlobalTheory_HomFixUniv_MapIff_gs_eval_Hom_be58d006b22f {R σ : Type} [CommRing R] (r : Z ⟶ X) (z : Z) (U : X.Opens) (h : r z ∈ U)
    (g : R →+* Γ(X, U)) (x : σ → Γ(X, U)) (F : MvPolynomial σ R) :
    gs r z U (MvPolynomial.eval₂Hom g x F) =
      MvPolynomial.eval₂Hom ((gsH r z U h).comp g) (fun j => gs r z U (x j)) F := by sorry

alias «GlobalTheory».«HomFixUniv».«MapIff».«gs_eval₂Hom» := P2M_GlobalTheory_HomFixUniv_MapIff_gs_eval_Hom_be58d006b22f
