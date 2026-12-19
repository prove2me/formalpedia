-- Prove2me | Theorems.hex_df.hex_8f.Thm_GlobalTheory_T_enlarged_base_lb2_rows
-- name    : GlobalTheory.T.enlarged_base_lb2_rows
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:09:08.381411+00:00
-- url     : https://prove2.me/theorems/df8f5207-0e48-541d-bb83-fba218160fe6
-- title:
--   T: enlarged base lb2 rows
-- statement:
--   The T construction uses the enlarged base lb2 rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EnlargedBaseLb2Rows.lean#L309-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EnlargedBaseLb2Rows.lean#L309-L327

import Mathlib
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StrictHenselianAcyclic
import Definitions.hex_6b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnlocalizedSaturatedState
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DofOTw
import Definitions.hex_12.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaPsi
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingSpecNormalisedCharacterEq
import Definitions.hex_c0.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSameData
import Definitions.hex_e3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseLevelCharacterEqProdSuperdiagonalSum
import Definitions.hex_33.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EigenCompatibleOfBadSet
import Definitions.hex_73.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDescentMapNonzeroOfSmallFieldFormStatement
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyNatCastNotMem
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChebSplitNd
import Definitions.hex_2c.hex_03.Def_Development_AutomorphicArithmetic_UnitTensorPairings_HeckeEigenspaceDescentOfEquivariantEquiv
import Definitions.hex_0d.hex_52.Def_Development_AutomorphicArithmetic_UnitTensorPairings_GaloisRepTransportOfCopyAll
import Definitions.hex_94.hex_4a.Def_Development_AutomorphicArithmetic_UnitTensorPairings_SidePlaceExistsOfCopyAll
import Definitions.hex_05.hex_eb.Def_Development_AutomorphicArithmetic_UnitTensorPairings_NonemptyCoefficientRingDataOfIsomorphicCMDatum
import Definitions.hex_25.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EnlargedBaseLb2Rows
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_e5.hex_23.Thm_Formalism_FourierDecayAlt_P_GeometricRayBounds_nexp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_5d.hex_3c.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_b0
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_c8.hex_9b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RationalHeckeScalars_RationalHeckeAt_row
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_cf.hex_ee.Thm_GlobalTheory_SeriesTie_ExportTie_rat
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_8e.hex_20.Thm_GlobalTheory_TwInputs_Move_RealMove_Sb
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.HeightCounting.SideCopy GlobalTheory.HeightCounting.SideCopy.Restage
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.T.enlarged_base_lb2_rows : PrN → SerN → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) {K : Ctx} {B' : Base} {f' : Top.Fr B'.toPre} {T' : TwDat B'} {w' : ColW B' f' T'}, KPx B' f' → Forced K B' T' → Start K B' f' T' w' → ∀ (B : Base) (f : Top.Fr B.toPre) (T : TwDat B) (w : ColW B f T), Enl B B' → HEq f' f → Start K B f T w → HEq w'.px w.px → HEq w'.I.sel w.I.sel → HEq w'.I.J w.I.J → HEq w'.δ w.δ → ∀ (P : Pre2 K w) (x : St P) (lb : StrictHenselianAcyclic hL x) (P' : Pre2 K w'), Ext P.z P'.z → ∀ (x' : St P') (l' : LI hL x'), SameGal (Dof x) (Dof x') → ∀ (N : TwNew (Dof x')) (ι : (Dof x).what₂.LL →+* (Dof x').what₂.LL) (e : ↥(Dof x').LL0 ≃+* ↥(Dof x).LL0), CopyN (Dof x) N ι e → ∀ (x'' : St P') (l'' : LI hL x''), x''.o = oTw x' N → HEq x''.m.z.R.toRealDat.toLevCh (GlobalTheory.Mem.R3.Tr.levCh (a := x'.o.Z) (oTw x' N).Z x'.m.z.R.toRealDat.toLevCh) → HEq l''.a.A.row (N.row l'.a.A.row) → HEq l''.Pq l'.Pq → HEq l''.rat.S (N.rat l'.rat.S) → HEq l''.rat.In.Sb l'.rat.In.Sb → HEq l''.rat.In.hL l'.rat.In.hL → HEq l''.rat.In.eig l'.rat.In.eig → HEq l''.rat.In.θ l'.rat.In.θ → ∀ (cHk : ∀ (i : (Dof x'').ntw.Tw) (_b : Bool) (_P : PlE (Dof x'').host), ((Dof x'').ntw.O i)ˣ), (∀ (i : (Dof x).ntw.Tw) (i' : (Dof x'').ntw.Tw) (b : Bool) (P : PlE (Dof x).host) (P' : PlE (Dof x'').host), HEq i i' → HEq P P' → HEq (cHk i' b P') (lb.b.Bs.cHk i b P)) → ∀ X : NExpTied (Dof x''), (∀ i j b k Q ψ (h1 : 1 ≤ j) (h2 : j ≤ (Dof x'').R.m) (hadm : NX.AdmTw (Dof x'') i k Q ψ), (X.mtV i j b k Q ψ h1 h2 hadm).QP = qpOf (Dof x'') l''.Pq Q ∧ (X.mtV i j b k Q ψ h1 h2 hadm).DP = qpOf (Dof x'') l''.Pq ((Dof x'').ntw.pD i)) → ∀ eF : (∀ i j b, 1 ≤ j → j ≤ (Dof x'').R.m → (Dof x'').nexp.Fm i j b ≃ₗ[FractionRing ((Dof x'').ntw.O i)] Fm l''.rat.S i j b), (∀ i j b (h1 : 1 ≤ j) (h2 : j ≤ (Dof x'').R.m) (y : (Dof x'').nexp.Fm i j b), y ∈ (Dof x'').nexp.Bsup i j b ↔ eF i j b h1 h2 y ∈ Bsup l''.rat.S i j b) → (∀ i j b (h1 : 1 ≤ j) (h2 : j ≤ (Dof x'').R.m) (g : G0g (Dof x'').nd) (y : (Dof x'').nexp.Fm i j b), eF i j b h1 h2 ((Dof x'').nexp.actG i j b g y) = actG l''.rat.S i j b (l''.rat.In.rho j h1 h2) (l''.rat.In.chi j h1 h2) g (eF i j b h1 h2 y)) → (∀ i j b (h1 : 1 ≤ j) (h2 : j ≤ (Dof x'').R.m) (k : ℕ) (P : PlE (Dof x'').host) (y : (Dof x'').nexp.Fm i j b), P ∉ (Dof x'').ntw.S0 i → IsSplitPl (Dof x'').host P → k ≤ (Dof x'').R.r → eF i j b h1 h2 ((Dof x'').nexp.hkF i j b k P y) = algebraMap ((Dof x'').ntw.O i) (FractionRing ((Dof x'').ntw.O i)) (cHk i b P) ^ k • hkF (Dof x'') l''.rat.S i j b (l''.rat.In.hL j) (l''.rat.In.hs j h1 h2) k P (eF i j b h1 h2 y)) → ∃ b0 : SettingsFormsState l''.a l''.rat l''.Pq, b0.Bs.exp = X ∧ b0.Bs.eF = eF := by sorry
