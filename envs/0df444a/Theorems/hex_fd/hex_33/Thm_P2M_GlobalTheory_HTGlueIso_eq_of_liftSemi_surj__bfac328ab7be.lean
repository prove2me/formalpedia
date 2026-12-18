-- Prove2me | Theorems.hex_fd.hex_33.Thm_P2M_GlobalTheory_HTGlueIso_eq_of_liftSemi_surj__bfac328ab7be
-- name    : P2M_GlobalTheory_HTGlueIso_eq_of_liftSemi_surj__bfac328ab7be
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:43:27.33148+00:00
-- url     : https://prove2.me/theorems/fd33cfb1-7297-5de1-bb2d-dd48d4ba8cbf
-- title:
--   P2 M Global Theory HTGlue Iso eq of lift Semi surj  bfac328ab7be: P2 M Global Theory HTGlue Iso eq of lift Semi surj  bfac328ab7be
-- statement:
--   The P2 M Global Theory HTGlue Iso eq of lift Semi surj  bfac328ab7be construction uses the P2 M Global Theory HTGlue Iso eq of lift Semi surj  bfac328ab7be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystalGluedHodgeGraphIsotropicOfDirections.lean#L68-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystalGluedHodgeGraphIsotropicOfDirections.lean#L68-L78

import Mathlib
import Definitions.hex_5e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingTsze
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_c5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationIffReductionGluedFilHtObject
import Definitions.hex_f7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPairingSkewHodgeLagrangian
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Definitions.hex_c5.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphIsotropicOfDirections
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTGlueIso
open GlobalTheory.AbDual
variable {k : Type} [Field k]
variable {d : ℕ}

theorem P2M_GlobalTheory_HTGlueIso_eq_of_liftSemi_surj__bfac328ab7be {K C C' : Type} [Field K] [CommRing C] [CommRing C'] [Algebra K C] {M M' M'' : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module C M'] [AddCommGroup M''] [Module C' M'']
    (P : M →ₛₗ[algebraMap K C] M') (hP : Function.Surjective (liftSemi P)) (σ : C →+* C')
    (Q : M' →ₛₗ[σ] M'') (P' : M → M'') (hQ : ∀ c, Q (P c) = P' c) (x : M' →ₗ[C] C) (x' : M'' →ₗ[C'] C')
    (h : ∀ c, x' (P' c) = σ (x (P c))) (c : M') : x' (Q c) = σ (x c) := by sorry

alias «GlobalTheory».«HTGlueIso».«eq_of_liftSemi_surj'» := P2M_GlobalTheory_HTGlueIso_eq_of_liftSemi_surj__bfac328ab7be
