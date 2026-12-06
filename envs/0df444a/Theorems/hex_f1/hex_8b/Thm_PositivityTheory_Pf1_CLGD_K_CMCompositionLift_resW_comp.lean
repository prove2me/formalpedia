-- Prove2me | Theorems.hex_f1.hex_8b.Thm_PositivityTheory_Pf1_CLGD_K_CMCompositionLift_resW_comp
-- name    : PositivityTheory.Pf1.CLGD.K.CMCompositionLift.resW_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:12:41.793303+00:00
-- url     : https://prove2.me/theorems/f18bf531-3be4-5ed4-bcb1-a3689a488796
-- title:
--   CMComposition Lift: res W comp
-- statement:
--   The CMComposition Lift construction uses the res W comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CMCompositionLift.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CMCompositionLift.lean#L30-L35

import Mathlib
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_08.hex_18.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CMCompositionLift
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.CMCompositionLift

theorem PositivityTheory.Pf1.CLGD.K.CMCompositionLift.resW_comp {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (X : CMExt E Ω) (Y : CMExt X.M Ω) {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
    {w' : HeightOneSpectrum (𝓞 X.M)} {w'' : HeightOneSpectrum (𝓞 (cmComp X Y).M)}
    (h : IsPlaceOver A w) (h' : IsPlaceOver A w') (h'' : IsPlaceOver A w'') :
    resW (E' := (cmComp X Y).M) h h'' = (resW h h').comp (resW (E := X.M) (E' := Y.M) h' h'') := by sorry
