-- Prove2me | Theorems.hex_fd.hex_e2.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_sIntFin_of
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.sIntFin_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:50:30.012783+00:00
-- url     : https://prove2.me/theorems/fde2d70a-bc88-5669-bd66-0b3961401b8d
-- title:
--   A: s Int Fin of
-- statement:
--   The A construction uses the s Int Fin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/SIntFinA.lean#L62-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/SIntFinA.lean#L62-L115

import Definitions.hex_31.hex_09.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_NIntAtZero
import Definitions.hex_66.hex_aa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_HaarUp
import Definitions.hex_11.hex_a7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_SIntFinA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.sIntFin_of (hSF : HaarUniqueSF) (hCW : ClosedW) (hCpW : CompactW) (hHW : HaarWExists) (hCN : ClosedN)
    (hHN : HaarNExists) (hGL : GNLower) (hNI : ∀ k r, NIntAt k r) : SIntFin := by sorry
