-- Prove2me | Theorems.hex_f5.hex_7a.Thm_GlobalTheory_DetHT_RegLoc_exists_hom
-- name    : GlobalTheory.DetHT.RegLoc.exists_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:54:28.071485+00:00
-- url     : https://prove2.me/theorems/f57a4eda-01ba-5c48-a261-12fac22a5a4a
-- title:
--   Reg Loc: exists hom
-- statement:
--   The Reg Loc construction uses the exists hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularLocalStatement.lean#L114-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularLocalStatement.lean#L114-L140

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_1c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtPlaceOfNeZeroMaximalStatement
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_67.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularOfValuationBoundedAtPoints
import Definitions.hex_84.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtPointSpecializingOutsideBasicOpen
import Definitions.hex_4d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularLocalStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_99.hex_36.Thm_GlobalTheory_AlgGroup_exists_hom
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_AnalyticHom_exists_hom
import Theorems.hex_92.hex_1f.Thm_GlobalTheory_CharTransport_exists_hom
import Theorems.hex_93.hex_4e.Thm_GlobalTheory_CoverGlue_exists_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_96.hex_44.Thm_GlobalTheory_FunDescent_exists_hom
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_GaugeHom_exists_hom
import Theorems.hex_ef.hex_2c.Thm_GlobalTheory_GenScheme_exists_hom
import Theorems.hex_02.hex_2f.Thm_GlobalTheory_GenSpread_exists_hom
import Theorems.hex_25.hex_2e.Thm_GlobalTheory_GeneratorLaw_exists_hom
import Theorems.hex_32.hex_01.Thm_GlobalTheory_InfAdeleCM_exists_hom
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_e1.hex_bb.Thm_GlobalTheory_KernelYoneda_exists_hom
import Theorems.hex_3c.hex_e6.Thm_GlobalTheory_MatchCoord_MeetsOpens_exists_hom
import Theorems.hex_fc.hex_0b.Thm_GlobalTheory_OneBasis_UnitGen_exists_hom
import Theorems.hex_bf.hex_d5.Thm_GlobalTheory_PairingFibre_exists_hom
import Theorems.hex_b6.hex_e6.Thm_GlobalTheory_Reg_LiftUnique_exists_hom
import Theorems.hex_b3.hex_78.Thm_GlobalTheory_RepUniq_exists_hom
import Theorems.hex_df.hex_e1.Thm_GlobalTheory_SchemeHomsFromPoints_exists_hom
import Theorems.hex_bd.hex_46.Thm_GlobalTheory_SecRingIso_exists_hom
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_de.hex_2c.Thm_GlobalTheory_TripleExt_exists_hom
import Theorems.hex_9b.hex_25.Thm_GlobalTheory_UU_FormalTorusPts_exists_hom
import Theorems.hex_3f.hex_0b.Thm_GlobalTheory_UnifPoint_exists_hom
import Theorems.hex_ff.hex_64.Thm_GlobalTheory_ZH_GradedCharts_exists_hom
import Theorems.hex_35.hex_69.Thm_GlobalTheory_ZH_IsoCone_exists_hom
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.DetHT
open GlobalTheory GlobalTheory.DetHT GlobalTheory.DetHT.RegLoc

theorem GlobalTheory.DetHT.RegLoc.exists_hom (F : Type) [Field F] [NumberField F] (A K : Type) [CommRing A] [Field K] [Algebra A K]
    (hinj : Function.Injective (algebraMap A K)) [Algebra (𝓞 F) A] [Algebra.FiniteType (𝓞 F) A] [CharZero A]
    (𝔪 : Ideal A) (t : K)
    (hne : 𝔪.map (algebraMap A (Algebra.adjoin A {t})) ⊔
      Ideal.span {(⟨t, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin A {t})} ≠ ⊤) (c : A) (hc : c ≠ 0) :
    ∃ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (φ : A →+* e.O) (τ : e.O),
      (∀ a : 𝓞 F, ((φ (algebraMap (𝓞 F) A a) : e.O) : AlgebraicClosure F) =
        algebraMap F (AlgebraicClosure F) (algebraMap (𝓞 F) F a)) ∧ (∀ m ∈ 𝔪, ¬ IsUnit (φ m)) ∧ φ c ≠ 0 ∧ ¬ IsUnit τ ∧
      ∀ a b : A, t * algebraMap A K a = algebraMap A K b → τ * φ a = φ b := by sorry
