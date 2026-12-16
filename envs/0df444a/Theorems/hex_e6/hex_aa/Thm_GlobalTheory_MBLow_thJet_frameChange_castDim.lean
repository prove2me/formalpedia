-- Prove2me | Theorems.hex_e6.hex_aa.Thm_GlobalTheory_MBLow_thJet_frameChange_castDim
-- name    : GlobalTheory.MBLow.thJet_frameChange_castDim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:39:01.656928+00:00
-- url     : https://prove2.me/theorems/e6aa764a-fd4b-593b-b5cd-2b831a2338ec
-- title:
--   MBLow: th Jet frame Change cast Dim
-- statement:
--   The MBLow construction uses the th Jet frame Change cast Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKeyValueTwoFibresLocalRing.lean#L84-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKeyValueTwoFibresLocalRing.lean#L84-L95

import Mathlib
import Definitions.hex_95.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KeyPBIff
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_3f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsJetsBaseChangePolarisedDatumStatement
import Definitions.hex_10.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaConstantsJetsLocalDomainStatement
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKeyDatumPolarisedAbelianLocalDomainStatement
import Definitions.hex_01.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinatesIntegralOfLinearlyIndependentReductioStatement
import Definitions.hex_1a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKeyDatumFibreOfGrpPullbackStatement
import Definitions.hex_d2.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsFirstJetsLinearIndependentStatement
import Definitions.hex_bc.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScalarMatrixBetweenKeyDataStatement
import Definitions.hex_2d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsJetsChangeSectionBasisStatement
import Definitions.hex_95.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyValueTwoFibresLocalRing
import Theorems.hex_9b.hex_de.Thm_GlobalTheory_AddCoeff_reindex
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex
import Theorems.hex_99.hex_ca.Thm_ReciprocityTheory_L2DbarEstimates_F_FlatWeightedEstimates_reindex
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.MBLow

theorem GlobalTheory.MBLow.thJet_frameChange_castDim {K : Type} [Field K] [CharZero K] (x : KeyIn K) (th : x.P.L.Sec) (hth) (v : Fin x.P.g → (epsR K ⟶ x.P.A)) (hv)
    (a : K) (M : Matrix (Fin x.P.g) (Fin x.P.g) K)
    (hth' : ∀ i, LB.Sec.f x.th i = constFn x.P.A.hom _ a * LB.Sec.f th i) (hv' : ∀ i, IsLieComb (M i) v (x.v i))
    {g : ℕ} (hg : x.P.g = g) (m : ℕ) (hm : Odd m) {I : Type} (pt : I → (baseOver (Sp K) ⟶ x.P.A)) (ϑ ϑ' : I → K)
    (J J' : I → Fin g → K)
    (h1 : ThJet ⟨x.P, x.g_pos, x.rig, x.rig_gen, th, hth, v, hv⟩ hg m pt ϑ J) (h2 : ThJet x hg m pt ϑ' J') :
    (∀ i, ϑ' i = a * ϑ i) ∧ ∃ c : Fin g → K, ∀ i j,
      J' i j = a * ∑ l, M.reindex (finCongr hg) (finCongr hg) j l * J i l + c j * ϑ i := by sorry
