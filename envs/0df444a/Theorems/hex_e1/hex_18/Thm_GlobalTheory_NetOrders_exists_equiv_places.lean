-- Prove2me | Theorems.hex_e1.hex_18.Thm_GlobalTheory_NetOrders_exists_equiv_places
-- name    : GlobalTheory.NetOrders.exists_equiv_places
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:15:52.846545+00:00
-- url     : https://prove2.me/theorems/e118d1c1-9b60-5b0b-8312-33e013c40af0
-- title:
--   Net Orders: exists equiv places
-- statement:
--   The Net Orders construction uses the exists equiv places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OrdersAuxiliaryFormAtPrimesEqFunctionField.lean#L84-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OrdersAuxiliaryFormAtPrimesEqFunctionField.lean#L84-L166

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_46.hex_91.Def_Formalism_LocalToGlobal_ProjectiveLattices_HtXfer
import Definitions.hex_6d.hex_ce.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTie
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
import Definitions.hex_cf.hex_69.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocalUnitReduction_IsUnitMkOfForallPrime
import Definitions.hex_e3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAE
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimes
import Definitions.hex_2c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRatioFormsAtPoints
import Definitions.hex_0e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RealisationValuesEqValuedPointOrdersStatement
import Definitions.hex_e8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsEquivCoverPointsPlacesBaseChangeStatement
import Definitions.hex_6f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsGaussRingMapToCompletionStatement
import Definitions.hex_02.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ComponentRingAwayGenericSectionQuotientStatement
import Definitions.hex_2d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrdersAuxiliaryFormAtPrimesEqFunctionField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
open GlobalTheory GlobalTheory.NetOrders
open ReciprocityTheory.ChartRestriction.G.T0 (Data KTf KTp OmS TVar algOpKT)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.NetOrders.exists_equiv_places {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
    (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ) {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
    {ι : Type} [Fintype ι] (Ω : ι → Type) [∀ c, Field (Ω c)] [∀ c, Algebra B.KO (Ω c)]
    (gF : ∀ c, X.Forms →ₐ[B.KO] Ω c)
    (hinj : ∀ (u : WeightFamilies.Wt D j) (F : B.Cusp j u), (∀ c, gF c (X.inc u F) = 0) → F = 0)
    (hsplit : ∀ (c : ι) (k : Fin N), ∃ g : B.Cusp j wL, gF c (X.inc wL g) = gF c (X.inc wL (w k)) ∧
      ∀ c', c' ≠ c → gF c' (X.inc wL g) = 0)
    (hB : ∀ c, CurveLoc.BirAt X N w (gF c)) (hC : ∀ c, CurveLoc.CountQAt X la N w (gF c))
    [FiniteDimensional (Kp X la N) (OsK X la w)] [IsReduced (OsK X la w)]
    {WT : Type} [AddCommGroup WT] {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)]
    [∀ c, Algebra B.KO (A c)] [∀ c, Algebra (𝓞 B.KO) (A c)] {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
    (d : Data B.KO ι Ω WT A) (hd : d.AxH 𝒜) (hs : d.S1) (eN : Fin (d.N + 1) ≃ Fin N)
    (hD : d.D = WeightFamilies.dimY D j) (h0 : ∀ c, gF c (X.inc wL (w (eN (d.jc c)))) ≠ 0)
    (hx : ∀ c k, d.x c k * gF c (X.inc wL (w (eN (d.jc c)))) = gF c (X.inc wL (w (eN ((d.jc c).succAbove k))))) :
    ∃ e : Pts (Op X la N) (OsK X la w) ≃ Σ c, {v // v ∈ d.PlOver la c}, ∀ ζ,
      fdeg ζ = d.fze hs (e ζ).1 (e ζ).2.1 ∧ ∃ κ : WithTop ℤ, κ ≠ ⊤ ∧ ∀ (m : ℕ) (F : X.Forms)
        (hF : Formalism.MainNotions.Gaps.EtaleWeightGaps.emb X la N F ∈ Vw X la N (addL (wt0 D j) wL m)),
        ord (unifO X la N) ζ (toOsK X la w (CurveLoc.fr0 X la N w m F hF)) =
          d.Wres (e ζ).1 (e ζ).2.1 (gF (e ζ).1 F) + m • κ := by sorry
