-- Prove2me | Theorems.hex_e5.hex_bb.Thm_GlobalTheory_HeightParts_IntLower_abel_sum
-- name    : GlobalTheory.HeightParts.IntLower.abel_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T07:00:41.148525+00:00
-- url     : https://prove2.me/theorems/e5bb36ad-28ad-591b-a9ab-171105f2a729
-- title:
--   Int Lower: abel sum
-- statement:
--   The Int Lower construction uses the abel sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightIntegralLieSlope.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightIntegralLieSlope.lean#L25-L35

import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_f3.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointIntegralityStatementStatement
import Definitions.hex_5e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSlopePointIntegralityStatement
import Definitions.hex_78.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatHeightStatementStatement
import Definitions.hex_cb.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaltingsStatementOfFlatHeightStatement
import Definitions.hex_55.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightAdditiveInSymbolsStatement
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightIntegralLieSlope
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightParts GlobalTheory.HeightParts.IntLower

theorem GlobalTheory.HeightParts.IntLower.abel_sum (N : ℕ) (u r : ℕ → ℝ) :
    -∑ i ∈ Finset.range N, u i * r i =
      ∑ i ∈ Finset.range (N - 1), (u i - u (i + 1)) * -(∑ l ∈ Finset.range (i + 1), r l) -
        u (N - 1) * ∑ l ∈ Finset.range N, r l := by sorry
