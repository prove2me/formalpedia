-- Prove2me | Theorems.hex_de.hex_44.Thm_GlobalTheory_PsCo_PcEF_eq_discreteSeries_of_lowestKType_casimir
-- name    : GlobalTheory.PsCo.PcEF.eq_discreteSeries_of_lowestKType_casimir
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:42:27.863903+00:00
-- url     : https://prove2.me/theorems/de44c8c3-5b27-58ef-bc2e-9033cc7c3e71
-- title:
--   Pc EF: eq discrete Series of lowest KType casimir
-- statement:
--   The Pc EF construction uses the eq discrete Series of lowest KType casimir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqDiscreteSeriesOfLowestKTypeCasimir.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqDiscreteSeriesOfLowestKTypeCasimir.lean#L15-L30

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_f6.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Arbitrary
import Definitions.hex_ec.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquiv
import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqDiscreteSeriesOfLowestKTypeCasimir
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF

theorem GlobalTheory.PsCo.PcEF.eq_discreteSeries_of_lowestKType_casimir : DatumEquiv := by sorry
