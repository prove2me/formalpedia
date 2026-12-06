-- Prove2me | Theorems.hex_fd.hex_2b.Thm_PositivityTheory_Pf1_CLGD_K_CMDescent_split_of
-- name    : PositivityTheory.Pf1.CLGD.K.CMDescent.split_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:12:54.157281+00:00
-- url     : https://prove2.me/theorems/fd2bbbe8-c8e8-5213-8d4d-1cfa48e7d4cb
-- title:
--   CMDescent: split of
-- statement:
--   The CMDescent construction uses the split of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CMDescent.lean#L418-L543
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CMDescent.lean#L418-L543

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_16.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CMDescent
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.UnitaryBC PositivityTheory.Pf1.CLGD.DescRes
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CMDescent
open ComplexConjugate
variable {F E Ω : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field E] [NumberField E] [Field Ω]
  [Algebra F E] [Algebra E Ω] [Algebra F Ω] [IsScalarTower F E Ω] [IsAlgClosure E Ω] [IsAlgClosure F Ω] [CharZero Ω]

theorem PositivityTheory.Pf1.CLGD.K.CMDescent.split_of (hFE : ∀ f : F, algebraMap F E f ∈ maximalRealSubfield E)
    (ψ : G F Ω →* ℂˣ) (hψo : IsOpen (ψ.ker : Set (G F Ω)))
    (hψc : ∀ (c : G F Ω) (j : Ω →+* ℂ), (∀ x, j (c x) = conj (j x)) → ψ c = 1)
    (A : ValuationSubring Ω)
    (hψA : ∀ σ ∈ Dec (F := F) A, ψ σ = 1 → ∀ e : E, σ (algebraMap E Ω e) = algebraMap E Ω e)
    (X : CMExt E Ω) (hX : (resG E (E' := X.M) (Ω := Ω)).range = ψ.ker.comap (res F (E := E) (Ω := Ω)))
    (w' : HeightOneSpectrum (𝓞 X.M)) (hw' : IsPlaceOver A w') : IsSplitAt w' := by sorry
