-- Prove2me | Theorems.hex_ff.hex_3f.Thm_GlobalTheory_LandherrSignature_form_eq
-- name    : GlobalTheory.LandherrSignature.form_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:25:20.9715+00:00
-- url     : https://prove2.me/theorems/ff3fe447-2f33-5bee-98db-18e1efef8a05
-- title:
--   Landherr Signature: form eq
-- statement:
--   The Landherr Signature construction uses the form eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DetNeZeroOfHasSignature.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DetNeZeroOfHasSignature.lean#L48-L55

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_72.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandherrAndLandherrSt
import Definitions.hex_13.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DetEqNormMulOfSelfDualSameSignatureStatement
import Definitions.hex_3b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DetNeZeroOfHasSignature
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.LandherrSignature

theorem GlobalTheory.LandherrSignature.form_eq {E V n : Type} [Field E] [StarRing E] [AddCommGroup V] [Module E V] [Fintype n]
    (h : V →ₗ⋆[E] V →ₗ[E] E) (b : Module.Basis n E V) (x y : n → E) :
    h (b.equivFun.symm x) (b.equivFun.symm y) = star x ⬝ᵥ ((Matrix.of fun i j => h (b i) (b j)) *ᵥ y) := by sorry
